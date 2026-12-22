import Proofs.Secp256k1Verify.RISCVInvocation

namespace Crypto.Secp256k1.Verify.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

open Crypto.RISCV64 (Access Addr Reg)
open Crypto.RISCV64.Linked (Replay fragment_replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.X25519.Invert.RISCV64 (Op scalar DataGrants observations observations_append dataGrants_append)
open Crypto.X25519.Invert.RISCV64 renaming execute → runOps
open Sign.RISCV64 (run_append)
open Crypto.Secp256k1.PublicKey (limbOr limbOr_zero orderWords orderWords_value)
open Sign (order)
open Sign.RISCV64 (scalarWords wordsAt)
open Sign.RISCV64 (storeWords store_public store_effect reduction reduction_public reduction_effect Readable store_grants reduction_grants)
open Crypto.Kzg.FrFromDigest (digestAt digestValue digest_words_value)

open Crypto.ARM64.Imported (canWrite_cells_eq)
attribute [local irreducible] initialKey request framed tested

structure Crossing (base : BitVec 64) (s t : CPU) : Prop where
  owner : Invocation base s
  stack : t.reg 2 = localSP s
  digest : t.reg 18 = s.reg 11
  signature : t.reg 19 = s.reg 12
  output : t.reg 20 = s.reg 13
  pool : t.reg 25 = base + 6176#64
  test : decodedValue (LiftX.lift (initialKey s)) (t.reg 10) t.mem (localSP s)
  pc : t.pc = if t.reg 10 = 0#64 then base + 84#64 else base + 1812#64
  stable : Stable (framed s).mem t.mem (localSP s) 992
  context : ScalarContext base (localSP s) (base + 6176#64) t

variable {base ev q} {s t : CPU}

theorem Invocation.saved (h : Invocation base s)
    (same : Stable (framed s).mem t.mem (localSP s) 992) :
    Spills (framed s).mem t.mem (s.reg 2 - 112#64) (s.reg 13) 104 :=
  ⟨same.range h.spillsClear,h.spillsOut⟩

theorem Invocation.output_write (h : Invocation base s)
    (same : Stable (framed s).mem t.mem (localSP s) 992) :
    (Access.write (s.reg 13) .double).permitted t.mem = true := by
  have clear : ClearRange (localSP s) 992 (s.reg 13) 8 :=
    ClearRange.region h.outputArea.valid h.outWork
  simp only [Access.permitted,Crypto.RISCV64.Width.bytes]
  rw [canWrite_cells_eq _ _ _ _ (same.range clear)]
  exact h.writable

theorem Invocation.afterLift (h : Invocation base s) (p : Decoded base s ev t) :
    ScalarContext base (localSP s) (base + 6176#64) t :=
  h.context.transfer p.update.outside (p.window h.context.point.mul.window)

theorem Invocation.keyStart (h : Invocation base s) (p : Decoded base s ev t) :
    KeyStart base t :=
  ⟨p.result.pc,(h.afterLift p).point.code,(h.afterLift p).point.exec⟩

theorem Invocation.cross (h : Invocation base s) (p : Decoded base s ev t) :
    Crossing base s (tested t) := by
  have v := p.result
  have eff := test_eq t
  have mem := eff.mem
  have reg (k : Reg) : (tested t).reg k = t.reg k := by unfold CPU.reg;rw [eff.regs]
  have same : Stable (framed s).mem (tested t).mem (localSP s) 992 := by
    rw [mem]
    exact p.update.outside
  refine ⟨h,?_,(reg _).trans v.digest,(reg _).trans v.signature,(reg _).trans v.output,(reg _).trans v.order,
    ?_,?_,same,?_⟩
  · exact (reg _).trans v.stack
  · rw [reg,mem];exact v.test
  · rw [reg,eff.pc]
    rw [v.pc]
    by_cases valid : t.reg 10 = 0#64 <;> simp only [valid,↓reduceIte,BitVec.add_assoc] <;> rfl
  · exact h.context.transfer same (by rw [mem];exact p.window h.context.point.mul.window)

theorem Crossing.accept (h : Crossing base s t)
    (valid : LiftX.lift (initialKey s) = some q) : BeforeScan base (request s) q t := by
  have z := h.test
  rw [valid,decodedValue] at z
  refine ⟨⟨?_,?_,?_,?_,h.pool⟩,?_,?_⟩
  · rw [h.stack,h.pool];exact h.context
  · rw [h.stack];exact h.owner.grants.transfer h.stable
  · rw [request];exact h.digest
  · rw [request];exact h.signature
  · rw [h.pc,if_pos z.1]
  · rw [h.stack,BitVec.add_zero];exact ⟨z.2.x,z.2.y,z.2.z⟩

theorem Crossing.reject (h : Crossing base s t)
    (invalid : LiftX.lift (initialKey s) = none) : Ready base s t none := by
  have z := h.test
  rw [invalid,decodedValue] at z
  exact ⟨⟨h.owner.initial,h.stack,h.owner.saved h.stable,
    h.context.point.code,h.context.point.exec,h.owner.aligned⟩,by rw [h.pc,z,if_neg (by decide)],z⟩

end Crypto.Secp256k1.Verify.RISCV64
