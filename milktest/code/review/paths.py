"""Set MILK_ROOT to a folder holding code/ and results/ to run the review on a frozen copy; default is the project itself."""
import os, pathlib
ROOT = pathlib.Path(os.environ.get("MILK_ROOT", pathlib.Path(__file__).resolve().parents[2]))
