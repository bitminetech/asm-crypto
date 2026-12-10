import Proofs.BlsFpPow.ARMStandardSeeds
import Proofs.BlsFpPow.ARMStandardSeedCopyExact

namespace Crypto.BlsFpPow.ARM64.Standard

open Arm64
open Crypto.Poly1305 (Word)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFpPow.ARM64 (fullStack tableInit begin_table tableAt)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpMul.ARM64 (tableInput)
open Crypto.BlsFp6Mul (toFp fromFp_toFp)
open Crypto.BlsFp12Conjugate.ARM64 (pairSource pairTarget)
open Crypto.Poly1305.ARM64 (addImm)
open Crypto.AES128CTR.ARM64 (RegisterFrame decoded_register_frame)
open EthLib.Cryptography.Bls (Fp)

def oneSeedResult (s : State) := runDecoded Crypto.BlsFpPow.ARM64.copy48 (runDecoded (pointAtOne 40 48) (captured s))
def baseSeedResult (s : State) := runDecoded Crypto.BlsFpPow.ARM64.copy48 (runDecoded basePointers s)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem seed_one_exact {base : Word} (c : Invocation base) :
    ∃ events, LinkedExecution (imageAt base) c.cpu events (oneSeedResult c.cpu) ∧ OneSeed c (oneSeedResult c.cpu) := by
  obtain ⟨early, entry, working⟩ := enter c
  let s := captured c.cpu
  let ready := runDecoded (pointAtOne 40 48) s
  have cap := captured_fields c.cpu
  have capPC : s.pc = base + 40#64 := by rw [cap.pc, c.pc]
  have ptr := one_pointers s base 40 48 capPC
  have readyLive : ready.status = .Running := ptr.status.trans (cap.status.trans c.live)
  have readyPC : ready.pc = base + 52#64 := by rw [ptr.pc, capPC]; bv_omega
  obtain ⟨middle, _, setup⟩ := wrapper_fragment seed_one_pointer_bytes capPC (entry.keeps_code c.wrapperLoaded) readyLive
  have w := working.move ptr.memory ptr.stack
  have target : pairTarget ready = (slot c.cpu 1).base := by rw [ptr.target, working.stack, slot_base]; rfl
  have apart : (fullStack c.cpu).Disjoint (oneArea base) := fun p h => c.constantsDisjoint p (.inr h.1) (.inl h.2)
  let out := runDecoded Crypto.BlsFpPow.ARM64.copy48 ready
  obtain ⟨late, path, value, _, ret, _, active, kept, _, _, r0, r19, r20⟩ :=
    copy_external_exact c 1 (oneArea base) 52 w readyLive readyPC target ptr.source c.validOne rfl apart c.oneRead
      seed_one_copy_bytes (setup.keeps_code (entry.keeps_code c.wrapperLoaded))
      (setup.keeps_code (entry.keeps_code c.productLoaded))
  have regs := one_seed_pointer_frame s
  unfold oneSeedResult
  refine ⟨(early ++ middle) ++ late, (entry.append setup).append path,
    ⟨kept, active, ?_, r0.trans ((regs.regs 0#5 (by decide)).trans cap.input),
      r19.trans ((regs.regs 19#5 (by decide)).trans cap.destination),
      r20.trans ((regs.regs 20#5 (by decide)).trans cap.exponent), ?_⟩⟩
  · rw [ret, readyPC]; bv_omega
  · rw [value, one_value]
    exact c.oneMatch

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem seed_base_exact {base : Word} (c : Invocation base) {s : State} (seed : OneSeed c s)
    (wrapper : (imageAt base .wrapper).CodeLoaded s.mem)
    (product : (imageAt base .product).CodeLoaded s.mem) :
    ∃ events, LinkedExecution (imageAt base) s events (baseSeedResult s) ∧ TableSeeds c (baseSeedResult s) := by
  let ready := runDecoded basePointers s
  have ptr := base_pointers s
  have readyLive : ready.status = .Running := ptr.status.trans seed.live
  have readyPC : ready.pc = base + 84#64 := by rw [ptr.pc, seed.pc]; bv_omega
  obtain ⟨early, _, setup⟩ := wrapper_fragment base_pointer_bytes seed.pc wrapper readyLive
  have w := seed.work.move ptr.memory ptr.stack
  have target : pairTarget ready = (slot c.cpu 2).base := by rw [ptr.target, seed.work.stack, slot_base]; rfl
  have source : pairSource ready = (inputArea c.cpu).base := ptr.source.trans seed.input
  let out := runDecoded Crypto.BlsFpPow.ARM64.copy48 ready
  obtain ⟨late, path, value, other, ret, _, active, kept, _, _, _, r19, r20⟩ :=
    copy_external_exact c 2 (inputArea c.cpu) 84 w readyLive readyPC target source c.validInput rfl c.stackInput c.inputRead
      seed_base_copy_bytes (setup.keeps_code wrapper) (setup.keeps_code product)
  have regs := base_pointer_frame s
  unfold baseSeedResult
  refine ⟨early ++ late, setup.append path, ⟨kept, active, ?_,
    r19.trans ((regs.regs 19#5 (by decide)).trans seed.destination),
    r20.trans ((regs.regs 20#5 (by decide)).trans seed.exponent), ?_, ?_⟩⟩
  · rw [ret, readyPC]; bv_omega
  · have apart : (slot c.cpu 2).Disjoint (slot c.cpu 1) := fun p h => slot_separated c (by decide : (1 : Slot).val < (2 : Slot).val) p ⟨h.2, h.1⟩
    rw [other 1 apart, ptr.memory]; exact seed.one
  · rw [value, base_value]; rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem start_table_exact {base : Word} (c : Invocation base) {s : State} (seed : TableSeeds c s)
    (wrapper : (imageAt base .wrapper).CodeLoaded s.mem) :
    ∃ events, LinkedExecution (imageAt base) s events (runDecoded tableInit s) ∧ TableAt c (runDecoded tableInit s) (fpInput c) 2 := by
  let out := runDecoded tableInit s
  have effect := begin_table s
  have live : out.status = .Running := effect.2.2.2.2.trans seed.live
  have regs := table_init_frame s
  obtain ⟨events, _, path⟩ := wrapper_fragment table_init_bytes seed.pc wrapper live
  have work := seed.work.move effect.2.2.2.1 effect.2.2.1
  refine ⟨events, path, ⟨work, live, effect.1, ?_,
    (regs.regs 19#5 (by decide)).trans seed.destination,
    (regs.regs 20#5 (by decide)).trans seed.exponent, ?_⟩⟩
  · rw [effect.2.1, seed.pc]; simp; bv_omega
  · intro i bound
    rw [effect.2.2.2.1]
    have choices : i.val = 0 ∨ i.val = 1 := by omega
    rcases choices with zero | one
    · have eq : i = 0 := Fin.ext zero
      subst i
      exact seed.one
    · have eq : i = 1 := Fin.ext one
      subst i
      exact seed.baseValue


end Crypto.BlsFpPow.ARM64.Standard
