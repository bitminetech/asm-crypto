import Proofs.Ed25519Sign.X86Qualified

open X86 Crypto.Baseline Crypto.Ed25519.Sign.X86_64
open Crypto.X86_64 (Environment ReportedAccess savedReg platformState)
open Crypto.Ed25519.ScalarReduce.X86_64 (blockAt)
open Crypto.Reference.Ed25519SignRFC (reference)

example (profile : LinkProfile) : Stateless.Equal (ed25519_sign.requirements profile) :=
  ed25519_sign.equal profile

example {profile base scope s t}
    (a : RootInput profile base scope s) (b : RootInput profile base scope t)
    (same : PubliclyAgrees a b) (envA envB : Environment scope) (tickA tickB : Nat) :
    ∃ u v events, Schedule envA tickA s events u ∧ Schedule envB tickB t events v ∧
      Result a u ∧ Result b v ∧ events.length ≤ limit a.message.bytes.size ∧
      (∀ e ∈ events, CallAccess scope (ReportedAccess e.1 e.2.1 e.2.2)) :=
  pairedSchedule a b same envA envB tickA tickB

set_option maxHeartbeats 2000000 in
example {profile base scope s out} (a : RootInput profile base scope s) (r : Result a out) :
    ((out.regs.get .rax).toNat,
      blockAt out.mem (s.regs.get .rdx) ++ blockAt out.mem (s.regs.get .rdx + 32#64)) =
      reference a.seed a.message.bytes ∧
    out.regs.get .rsp = s.regs.get .rsp + 8#64 ∧
    out.rip = s.mem.readSize .q (s.regs.get .rsp) ∧ out.regs.get .rax = 0#64 ∧
    (∀ i : Fin 6, out.regs.get (savedReg i) = s.regs.get (savedReg i)) ∧
    out.fsBase = s.fsBase ∧ out.gsBase = s.gsBase ∧ out.xmm = s.xmm ∧ out.mxcsr = s.mxcsr :=
  by
    refine ⟨?_, r.stack, r.pc, r.status, r.regs, congrArg Prod.fst r.platform,
      congrArg (·.2.1) r.platform, congrArg (·.2.2.1) r.platform, congrArg (·.2.2.2.1) r.platform⟩
    simpa only [signatureBytes, signatureBlock, show BitVec.ofNat 64 0 = 0#64 from rfl,
      BitVec.add_zero] using r.signature
