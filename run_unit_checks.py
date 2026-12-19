"""Optional additional check. Copy next to test_verify.py and verify.py."""
from pathlib import Path
import unittest


def main():
    directory = Path(__file__).resolve().parent
    suite = unittest.defaultTestLoader.discover(str(directory), pattern="test_verify.py")
    if not suite.countTestCases():
        raise SystemExit("No verification tests found")
    if not unittest.TextTestRunner(verbosity=2).run(suite).wasSuccessful():
        raise SystemExit(1)


if __name__ == "__main__":
    main()
