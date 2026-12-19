// Package studioui embeds the Studio Vite bundle, not the source tree.
package studioui

import (
	"embed"
	"io/fs"
)

//go:embed dist*
var bundle embed.FS

func HasBundle() bool {
	_, err := fs.Stat(bundle, "dist/index.html")
	return err == nil
}

type emptyFS struct{}

func (emptyFS) Open(string) (fs.File, error) { return nil, fs.ErrNotExist }

func Assets() fs.FS {
	assets, err := fs.Sub(bundle, "dist")
	if err != nil || !HasBundle() {
		return emptyFS{}
	}
	return assets
}
