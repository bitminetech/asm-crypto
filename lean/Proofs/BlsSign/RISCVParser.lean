import Proofs.BlsSign.RISCVLaunch
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsSign.RISCV64.Stages

open Crypto.Baseline
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.RISCV64 (CPU Access)
open Crypto.Poly1305.RISCV64 (CodeGrants savedOffset reservedStack)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)

variable {l : Layout} {msg : Input l.child l.msg} {dst : Input l.child EthLib.Cryptography.Bls.Signatures.DST}
  {base : Address} {a b s t : CPU} {fast : Bool}


open Crypto.BlsHashToG2Point (savedAt)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.BlsSkToPk (accepted accepted_status)
open Crypto.BlsSkToPk.RISCV64 (secretOut)
open Crypto.Kzg.FrSub (modulusWords)

structure ParserAccess (s : CPU) : Prop where
  literal : BlsSecretKey.RISCV64.validModulus s

structure Parsed (l : Layout) (msg : Input l.child l.msg) (base : Address) (a s : CPU) : Prop where
  frame : ParsedFrame l msg a s
  pc : s.pc = base + 44#64
  status : s.reg 10 = if accepted (inputKey l a) then 0#64 else 4#64

theorem Launched.parse (p : Launched l msg base a s) (v : Space l (a.reg 2) 3232)
    (r : ParserAccess s) (even : base.toNat % 2 = 0) :
    Parsed l msg base a (secretOut s) := by
  obtain ⟨pos,result,sp,m,w,o,gp,tp,written⟩ := secret_effect s r.literal
  rw [p.ptr,p.scalar] at written
  have decoded : Decoded l (a.reg 2) 3232 112 32 a.mem (spills a) (secretOut s).mem :=
    decode_frame v (by decide) (by decide) p.frame p.saved written
  rw [p.key v,accepted_status] at result
  have aligned : (base + 44#64).toNat % 2 = 0 := by
    rw [BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64),Nat.add_mod,even]
    decide
  rw [p.link] at pos
  exact ⟨⟨decoded,sp.trans p.stack,m.trans p.message,w.trans p.work,o.trans p.signature,
    gp.trans p.gp,tp.trans p.tp⟩,pos.trans (Crypto.HMACSHA256.RISCV64.aligned_link _ aligned),result⟩

#print axioms Launched.parse

end Crypto.BlsSign.RISCV64.Stages
