package version

import (
	"os"
	"os/exec"
	"runtime/debug"
	"testing"
)

func TestVersionParity(t *testing.T) {
	const want = "0.4.1.dev0"
	root, err := os.ReadFile("../../VERSION")
	if err != nil {
		t.Fatal(err)
	}
	if string(root) != want+"\n" {
		t.Errorf("VERSION must contain exactly one line %q, got %q", want, root)
	}
	if embeddedVersion != string(root) {
		t.Error("stale version.txt: run go generate ./internal/version")
	}
	if got := BaseVersion(); got != want {
		t.Errorf("BaseVersion() = %q, want %q", got, want)
	}

	// Open the input in Go so the test cache tracks changes to pyproject.toml.
	project, err := os.Open("../../pyproject.toml")
	if err != nil {
		t.Fatal(err)
	}
	defer project.Close()
	const readVersion = `import sys, tomllib; print(tomllib.load(sys.stdin.buffer)["project"]["version"], end="")`
	cmd := exec.Command("python3", "-I", "-B", "-c", readVersion)
	cmd.Stdin = project
	got, err := cmd.CombinedOutput()
	if err != nil {
		t.Fatalf("read pyproject.toml: %v: %s", err, got)
	}
	if string(got) != want {
		t.Errorf("pyproject.toml [project].version = %q, want %q", got, want)
	}
}

func TestDisplayVersion(t *testing.T) {
	want := BaseVersion()
	if info, ok := debug.ReadBuildInfo(); ok {
		want = formatVersion(info.Settings)
	}
	if got := DisplayVersion(); got != want {
		t.Errorf("DisplayVersion() = %q, want %q", got, want)
	}
}

func TestFormatVersion(t *testing.T) {
	rev := debug.BuildSetting{Key: "vcs.revision", Value: "abc123"}
	clean := debug.BuildSetting{Key: "vcs.modified", Value: "false"}
	dirty := debug.BuildSetting{Key: "vcs.modified", Value: "true"}
	for _, tc := range []struct {
		name     string
		settings []debug.BuildSetting
		suffix   string
	}{
		{"unstamped", nil, ""},
		{"clean", []debug.BuildSetting{rev, clean}, " (abc123)"},
		{"dirty", []debug.BuildSetting{dirty, rev}, " (abc123-dirty)"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			if got, want := formatVersion(tc.settings), BaseVersion()+tc.suffix; got != want {
				t.Errorf("formatVersion() = %q, want %q", got, want)
			}
		})
	}
}
