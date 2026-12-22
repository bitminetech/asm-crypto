import Proofs.Secp256k1Verify.X86Invocation

namespace Crypto.Secp256k1.Verify.X86_64
open X86
open Crypto.X86_64 (byteView byteView_write64)
open Crypto.Baseline (Authority)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.ChaCha20.X86_64 renaming execute → runOps
open ECDH.X86_64 (parentTrace observes DataGrants trace_append data_grants_append)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Poly1305.X86_64 (DataPermitted execute_append)
open Crypto.Secp256k1.PublicKey (limbOr limbOr_zero orderWords orderWords_value)
open Sign (order)
open Crypto.P256.PointLoad.X86_64 (limbs)
open Sign.X86_64 (storeWords store_public store_effect reduction reduction_public reduction_effect Allowed store_grants reduction_grants)
open Crypto.Kzg.FrFromDigest (digestAt digestValue digest_words_value)

open Crypto.ARM64.Imported (canWrite_cells_eq)
attribute [local irreducible] initialKey request framed tested

structure Crossing (base : BitVec 64) (a : Authority) (s t : Cpu) : Prop where
  owner : Invocation base a s
  stack : t.regs.get .rsp = localSP s
  digest : t.regs.get .r13 = s.regs.get .rsi
  signature : t.regs.get .r14 = s.regs.get .rdx
  output : t.regs.get .rbx = s.regs.get .rcx
  pool : t.regs.get .r15 = base + 6192#64
  live : t.ms = none
  test : decodedValue (LiftX.lift (initialKey s)) (t.regs.get .rax) (byteView t.mem) (localSP s)
  pc : t.rip = if t.regs.get .rax = 0#64 then base + 57#64 else base + 1115#64
  stable : Stable (byteView (framed s).mem) (byteView t.mem) (localSP s) 920
  context : ScalarContext base a (localSP s) (base + 6192#64) t

variable {base a ev q} {s t : Cpu}

theorem Invocation.saved (h : Invocation base a s)
    (same : Stable (byteView (framed s).mem) (byteView t.mem) (localSP s) 920) :
    Spills (byteView (framed s).mem) (byteView t.mem) (spills s).base (s.regs.get .rcx) 56 :=
  ⟨same.range h.spillsClear,h.spillsOut⟩

theorem Invocation.afterLift (h : Invocation base a s) (p : Decoded base a s ev t) :
    ScalarContext base a (localSP s) (base + 6192#64) t :=
  h.context.transfer p.update.outside

theorem Invocation.keyStart (h : Invocation base a s) (p : Decoded base a s ev t) :
    KeyStart base a t :=
  ⟨p.result.pc,p.result.live,(h.afterLift p).point.code,h.invalidTarget⟩

theorem Invocation.cross (h : Invocation base a s) (p : Decoded base a s ev t) :
    Crossing base a s (tested t) := by
  have v := p.result
  have eff := (h.keyStart p).effect
  have mem := eff.mem
  have reg (k : GPR) : (tested t).regs.get k = t.regs.get k := by rw [eff.regs]
  have same : Stable (byteView (framed s).mem) (byteView (tested t).mem) (localSP s) 920 := by
    rw [mem]
    exact p.update.outside
  refine ⟨h,?_,(reg _).trans v.digest,(reg _).trans v.signature,(reg _).trans v.output,(reg _).trans v.order,
    eff.live,?_,?_,same,?_⟩
  · exact (reg _).trans v.stack
  · rw [reg,mem];exact v.test
  · rw [reg,eff.pc]
    rw [v.pc]
    by_cases valid : t.regs.get .rax = 0#64 <;> simp only [valid,↓reduceIte,BitVec.add_assoc] <;> rfl
  · exact h.context.transfer same

theorem Crossing.accept (h : Crossing base a s t)
    (valid : LiftX.lift (initialKey s) = some q) : BeforeScan base a (request s) q t := by
  have z := h.test
  rw [valid,decodedValue] at z
  refine ⟨⟨?_,?_,?_,?_,h.pool,h.live⟩,?_,?_⟩
  · rw [h.stack,h.pool];exact h.context
  · rw [h.stack];exact h.owner.grants.transfer h.stable
  · rw [request];exact h.digest
  · rw [request];exact h.signature
  · rw [h.pc,if_pos z.1]
  · rw [h.stack,BitVec.add_zero];exact ⟨z.2.x,z.2.y,z.2.z⟩

theorem Crossing.reject (h : Crossing base a s t)
    (invalid : LiftX.lift (initialKey s) = none) : Ready base a s t none := by
  have z := h.test
  rw [invalid,decodedValue] at z
  exact ⟨⟨h.owner.initial,h.stack,h.live,h.owner.saved h.stable,
    h.context.point.code⟩,by rw [h.pc,z,if_neg (by decide)],z⟩

end Crypto.Secp256k1.Verify.X86_64
