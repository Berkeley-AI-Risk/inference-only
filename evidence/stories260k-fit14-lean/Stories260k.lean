/-
  Root module for the `Stories260k` Lean 4 verification package.
  Importing `Stories260k` checks every netlist model, specification,
  differential/NBA regression, and formal proof in one `lake build`.
-/

import Stories260k.Bit4
import Stories260k.Primitives
import Stories260k.Netlist
import Stories260k.Observer
import Stories260k.Spec.Program
import Stories260k.Spec.PublicRom
import Stories260k.Spec.Service
import Stories260k.Spec.ServiceV2
import Stories260k.Spec.CacheCorrect
import Stories260k.Generated.StartupNetlist
import Stories260k.Generated.RomData
import Stories260k.Generated.ServiceNetlist
import Stories260k.Generated.ServiceSubmodules
import Stories260k.Generated.ObserverContacts
import Stories260k.Generated.SvexContacts
import Stories260k.VerilogElab
import Stories260k.VerilogSem
import Stories260k.PrimVerify
import Stories260k.SvexSem
import Stories260k.SvexVerify
import Stories260k.Proof.PrimVerifySound
import Stories260k.Proof.NonblockingRegression
import Stories260k.Proof.PowerupBoundary
import Stories260k.Proof.Monotonicity
import Stories260k.Proof.AssertedReset
import Stories260k.Proof.RomBinding
import Stories260k.Proof.SubmoduleEquiv
import Stories260k.Proof.GowinSim
import Stories260k.Proof.GowinTransfer
import Stories260k.Proof.TopTheorems
import Stories260k.Proof.VerilogTransfer
import Stories260k.Proof.SvexVerifyBase
import Stories260k.Proof.SvexVerifyTables
import Stories260k.Proof.SvexVerifySym
import Stories260k.Proof.SvexVerifySound
import Stories260k.Proof.SvexObserverTransfer
import Stories260k.Proof.SvexStepFacts
import Stories260k.Proof.SvexTransfer
import Stories260k.Proof.AxiomAudit
