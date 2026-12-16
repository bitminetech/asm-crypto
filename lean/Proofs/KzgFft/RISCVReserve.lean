import Proofs.KzgBatchInverse.RISCVReserve
import Proofs.KzgFft.RISCVCapture

set_option autoImplicit false
namespace Crypto.Kzg.Fft.RISCV64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Crypto.RISCV64 (CPU Access)
open Crypto.Kzg.Fft.RISCV64.Linked (Replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrMul (riscvInstructions riscvFetchSuffix)

set_option maxRecDepth 18000
set_option maxHeartbeats 4200000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Crypto.Kzg.RootsOfUnity.Qualified.RISCV64 (Op runCode observations DataGrants scalar)
set_option linter.unusedSimpArgs false


set_option maxHeartbeats 3200000
variable {c : Context} {s t : CPU}

open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.Kzg.BatchInverse (Stored stored_limbs)

open Crypto.ARM64.Imported (caller_region_contains_offset caller_region_read caller_region_write caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (writeWords_canRead writeWords_outside frameMem)
open Crypto.Kzg.BatchInverse.RISCV64 (save_effect save_grants)
theorem saved_frame (s : CPU) (space : (layoutAt s).Good) :
    Outside (layoutAt s).savedArea s.mem (Crypto.Kzg.BatchInverse.RISCV64.saved s).mem := by
  have fits : (layoutAt s).bytes - (layoutAt s).saved + (layoutAt s).saved ≤ (layoutAt s).bytes := by
    simp only [layoutAt,Stack.bytes]
    decide
  have v : (layoutAt s).savedArea.Valid := space.extent _ _ fits
  intro p away
  have delta := caller_outside_delta _ v p away
  rw [space.saved_eq] at delta
  rw [(save_effect s).memory]
  exact writeWords_outside _ _ _ 13 p (Nat.le_trans (by decide : 13*8 ≤ 112) delta)


theorem Ready.outside (h : Ready c c.entry) : Outside c.frame.area (view c.entry) (savedMemory c.entry) :=
  (saved_frame _ h.layout.good).widen h.saveArea

theorem Ready.saveWrite (h : Ready c c.entry) (j : Fin 13) :
    (Access.write (c.entry.reg 2#5 - 112#64 + BitVec.ofNat 64 (8*j.val)) .double).permitted c.entry.mem = true := by
  have w := caller_region_write _ _ (save_valid h.layout.good)
    (fun p hp => h.write p (.inl (h.saveArea p hp))) (8*j.val) 8 (by change 8*j.val+8 ≤ 112;omega)
  rw [h.layout.good.saved_eq] at w
  simp only [Access.permitted,Crypto.RISCV64.Width.bytes,Bool.and_eq_true,beq_iff_eq]
  refine ⟨?_,w⟩
  have eq := h.layout.stack
  change (c.entry.reg 2#5 - 176#64).toNat % 16 = 0 at eq
  simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat] at eq ⊢
  omega

theorem Ready.countRead (h : Ready c c.entry) :
    (Access.read (c.entry.reg 11#5) .double).permitted (savedMemory c.entry) = true := by
  have a := caller_region_read _ _ h.layout.valid.length (fun p hp => h.read p (.inl (.inl (.inr (.inl hp))))) 0 8 le_rfl
  rw [show BitVec.ofNat 64 0 = 0#64 by rfl,BitVec.add_zero] at a
  simp only [Access.permitted,Crypto.RISCV64.Width.bytes,Bool.and_eq_true,beq_iff_eq]
  refine ⟨h.layout.aligned.2.1,?_⟩
  rw [savedMemory,(save_effect _).memory]
  exact writeWords_canRead _ _ _ _ _ _ a

theorem Ready.flagRead (h : Ready c c.entry) :
    (Access.read (c.entry.reg 13#5) .double).permitted (savedMemory c.entry) = true := by
  have a := caller_region_read _ _ h.layout.valid.mode (fun p hp => h.read p (.inl (.inl (.inr (.inr hp))))) 0 8 le_rfl
  rw [show BitVec.ofNat 64 0 = 0#64 by rfl,BitVec.add_zero] at a
  simp only [Access.permitted,Crypto.RISCV64.Width.bytes,Bool.and_eq_true,beq_iff_eq]
  refine ⟨h.layout.aligned.2.2.2,?_⟩
  rw [savedMemory,(save_effect _).memory]
  exact writeWords_canRead _ _ _ _ _ _ a


theorem pointers_grants (s : CPU)
    (r : (Access.read (s.reg 11#5) .double).permitted s.mem = true)
    (w : (Access.read (s.reg 13#5) .double).permitted s.mem = true) :
    DataGrants pointers s := by
  simp (config := {decide := true}) [pointers,setupOps,DataGrants,
    observations,Op.accesses,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.X25519.Invert.RISCV64.Op.step,Crypto.X25519.Invert.RISCV64.Op.accesses,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,CPU.put,CPU.advance,CPU.write,
    Crypto.RISCV64.Width.store,CPU.reg] at r w ⊢
  exact ⟨r,w⟩

theorem Ready.captureRights (h : Ready c c.entry) : DataGrants setup c.entry := by
  have a := save_effect c.entry
  have b := pointers_grants (BatchInverse.RISCV64.saved c.entry) (by rw [a.output];exact h.countRead)
    (by rw [a.dest];exact h.flagRead)
  have g := save_grants c.entry h.saveWrite
  rcases g with ⟨g0,g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12,g13,_⟩
  exact ⟨g0,g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12,g13,b⟩

theorem Ready.reserve (h : Ready c c.entry) (alive : Live c.entry) :
    c.Path c.entry (entryEvents c) (captured c) ∧ Initialized c (captured c) ∧
    Outside c.frame.area (view c.entry) (view (captured c)) := by
  have e := initial_effect c
  refine ⟨?_,e,by rw [e.memory];exact h.outside⟩
  have site : c.base = c.base + BitVec.ofNat 64 0 := by simp
  have r := h
  exact Linked.fragment_replay (main_checked c.base fragments.setupOK) site r.code r.exec h.captureRights

#print axioms Ready.reserve
end Crypto.Kzg.Fft.RISCV64
