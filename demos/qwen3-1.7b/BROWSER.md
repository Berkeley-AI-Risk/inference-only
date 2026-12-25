# Qwen browser interface

[Guide](README.md) · [Model preparation](INSTALL.md)

The host code translates between text and token IDs and displays replies.
It needs a configured FPGA for inference. The measured image is private.
The browser fixtures below exercise the interface without connecting to it.

From the repository root, use a fresh environment with Python 3.12.

```sh
python3.12 -m venv /tmp/qwen-browser
/tmp/qwen-browser/bin/python -m pip install -r demos/qwen3-1.7b/host/requirements-browser.txt
/tmp/qwen-browser/bin/python -B -m unittest discover -s demos/qwen3-1.7b/host -p 'test_*.py'
```

A passing fixture checks host behavior. It cannot establish the identity of
an installed client or a running FPGA.
