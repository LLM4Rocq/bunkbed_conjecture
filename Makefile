# Full project build + assumption audit for the bunkbed development.
# usage: make [all] [audit] [clean]

FILES = theories/Statement.v theories/Part.v theories/Perc.v \
        theories/Sanity.v theories/Count.v theories/Bunkbed.v \
        theories/AdjG82.v theories/GadgetS.v theories/Gadget.v \
        theories/Outer.v theories/Score.v theories/Aggregate.v \
        theories/Glue.v theories/Glue2.v theories/Challenge.v \
        theories/Main.v theories/Solution.v

all: $(FILES)
	rocq makefile -f _RocqProject $(FILES) -o Makefile.rocq
	$(MAKE) -f Makefile.rocq -j8

audit: all
	printf 'From mathcomp Require Import boot.\nFrom Bunkbed Require Import Main Solution.\nPrint Assumptions Bunkbed.Main.bunkbed_counterexample.\nPrint Assumptions Bunkbed.Solution.bunkbed_counterexample.\n' > sh_audit_check.v
	rocq c -Q theories Bunkbed sh_audit_check.v
	rm -f sh_audit_check.v sh_audit_check.vo sh_audit_check.glob \
	      sh_audit_check.vok sh_audit_check.vos sh_audit_check.aux
	grep -rn 'Admitted\|admit \|Axiom\|Parameter\|Abort' theories/*.v \
	      | grep -v 'Challenge.v:[0-9]*:Proof. Admitted.'; [ $$? -eq 1 ]

clean:
	-[ -f Makefile.rocq ] && $(MAKE) -f Makefile.rocq clean
	rm -f theories/*.vo theories/*.vok theories/*.vos
	rm -f theories/*.glob theories/*.aux theories/.[!.]*.aux
	rm -f sh_audit_check.* Makefile.rocq Makefile.rocq.conf \
	      .Makefile.rocq.d *.lia.cache

.PHONY: all audit clean
