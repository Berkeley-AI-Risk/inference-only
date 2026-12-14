"""Elaborate the raw hardware hierarchy with pyslang 12.2.0."""
from pathlib import Path
import os,sys,pyslang
os.chdir(Path(sys.argv[1]))
d=pyslang.driver.Driver()
d.addStandardArgs()
d.setTerminalColorsEnabled(False)
cmd='slang --top q533_card -I. -DSYNTHESIS '+ ' '.join(Path("sources.f").read_text().split())
if not (d.parseCommandLine(cmd) and d.processOptions() and d.parseAllSources() and d.runFullCompilation()):
    sys.exit(1)
