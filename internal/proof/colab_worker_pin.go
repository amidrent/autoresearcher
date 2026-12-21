package proof

import "fmt"

const ColabWorkerScriptSHA256 = "87eb7c4c28b4450afafe1b590c56ebf96c04db9b95945fef3e776d45279c7020"

func init() { colabWorkerScriptSHA256 = ColabWorkerScriptSHA256 }

// Read once through O_NOFOLLOW, then transmit these exact bytes (never reopen
// the checkout by name after verifying its digest).
func pinnedColabWorker(repo string) ([]byte, error) {
	d, err := pinDir(repo, false, true)
	if err != nil {
		return nil, err
	}
	defer d.Close()
	data, err := d.ReadFile("scripts/ar-colab-worker.py", toolLimit)
	if err != nil || digest(data) != ColabWorkerScriptSHA256 {
		return nil, fmt.Errorf("%w: Colab worker pin", ErrInvalid)
	}
	return data, nil
}
