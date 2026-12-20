import Proofs.BlsFp2NegLegacy.RISCVEntry

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000
namespace Crypto.BlsFp2NegLegacy.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Add.ARM64 (fieldRegion readCoefficients)
open Crypto.BlsFp12Conjugate (copied_outside)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.BlsFp2MulNr.RISCV64 (input output temporary frameMemory)

structure Boundary (s : CPU) : Prop extends
    Frame s.mem (stack s) (temporary s) (input s) (output s) (pool s.pc) where
  evenPC : s.pc.toNat % 2 = 0
  evenReturn : (s.reg 1#5).toNat % 2 = 0

def finished (s : CPU) := returned true (returned false (entered s))

theorem local_frame {high : Bool} {base other : Addr} {s : CPU}
    (h : Preconditions high base other s) (p : Addr)
    (tmp : ¬(block (s.reg 2#5)).Contains p)
    (out : ¬(block (result high s)).Contains p) :
    (returned high s).mem.cells p = s.mem.cells p := by
  have fact := phase_effect high base other s h
  have prep := prepare_effect high s h.scratch h.input h.separate
  rw [fact.1.result]
  apply Eq.trans (writeWords_outside _ _ _ 6 p (caller_outside_delta _ h.output p out))
  change (prepared high s).mem.cells p = _
  rw [prep.memory]
  exact copied_outside _ _ _ 6 h.scratch p tmp

structure Body (s : CPU) : Prop where
  stack : (finished s).reg 2#5 = temporary s
  value : (readCoefficients (finished s).mem (output s)).values =
    BlsFp2Neg.reference (readCoefficients s.mem (input s)).bytes
  outside : ∀ p, ¬(block (temporary s)).Contains p → ¬(fieldRegion (output s)).Contains p →
    (finished s).mem.cells p = (frameMemory s).cells p

structure Ready (s : CPU) (high : Bool) (u : CPU) : Prop where
  args : ∃ other, Preconditions high s.pc other u
  sp : u.reg 2#5 = temporary s
  src : u.reg 18#5 = input s
  dst : u.reg 9#5 = output s

attribute [local irreducible] entered returned
theorem stages (s : CPU) (b : Boundary s) :
    Ready s false (entered s) ∧ Ready s true (returned false (entered s)) ∧
    (finished s).pc = s.pc + 100#64 := by
  have e := entry s
  obtain ⟨h, read⟩ := b.toFrame.after_entry (entry_outside s b.stackValid)
  have layout : Layout (entered s).mem ((entered s).reg 2#5) ((entered s).reg 18#5)
      ((entered s).reg 9#5) (pool s.pc) := by rw [e.stack, e.savedSrc, e.savedDst]; exact h
  obtain ⟨low, high, _⟩ := body_effect (entered s) s.pc b.evenPC e.pc layout
  obtain ⟨_, _, sp, dst, src⟩ := phase_effect false _ _ _ low
  obtain ⟨_, ret, finalSp, _, _⟩ := phase_effect true _ _ _ high
  refine ⟨⟨⟨_, low⟩, e.stack, e.savedSrc, e.savedDst⟩,
    ⟨⟨_, high⟩, sp.trans e.stack, src.trans e.savedSrc, dst.trans e.savedDst⟩, ?_⟩
  apply ret.trans
  apply Crypto.HMACSHA256.RISCV64.aligned_link
  rw [if_pos rfl, BitVec.toNat_add, BitVec.toNat_ofNat]
  have even := b.evenPC
  omega

theorem body (s : CPU) (b : Boundary s) : Body s := by
  have e := entry s
  obtain ⟨h, read⟩ := b.toFrame.after_entry (entry_outside s b.stackValid)
  have layout : Layout (entered s).mem ((entered s).reg 2#5) ((entered s).reg 18#5)
      ((entered s).reg 9#5) (pool s.pc) := by rw [e.stack, e.savedSrc, e.savedDst]; exact h
  obtain ⟨low, high, val⟩ := body_effect (entered s) s.pc b.evenPC e.pc layout
  obtain ⟨_, _, sp, dst, _⟩ := phase_effect false _ _ _ low
  obtain ⟨_, _, finalSp, _, _⟩ := phase_effect true _ _ _ high
  change (readCoefficients (finished s).mem ((entered s).reg 9#5)).values = _ at val
  rw [e.savedDst, e.savedSrc, read] at val
  refine ⟨finalSp.trans (sp.trans e.stack), val, ?_⟩
  intro p tmp out
  have outside := outside_lane b.output out
  rw [← e.memory]
  apply (local_frame high p (by rw [sp, e.stack]; exact tmp)
    (by rw [result, dst, e.savedDst]; exact outside true)).trans
  apply local_frame low p (by rw [e.stack]; exact tmp)
  simp only [result, e.savedDst, show offset false = 0#64 from rfl, BitVec.add_zero]
  exact outside false

end Crypto.BlsFp2NegLegacy.RISCV64
