package proof

import "fmt"

const ColabWorkerScriptSHA256 = "befd2f6d576134672adcd8332c8fb8c9f856a384109dab23f211d5bc77c7e28d"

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
