import Proofs.BlsFp6SubStandard.ARMResources

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFp6SubStandard.ARM64

open Arm64
open Crypto.Baseline Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.HMACSHA256 (regionSlice_valid)
open Crypto.HMACSHA256.ARM64 (savedRegister writeWords_outside writeWords_perm)
open Crypto.Poly1305.ARM64 (Replay)
open Crypto.BlsFp2SubStandard.ARM64 (entered entered_fields savedMemory enter_effect)

def start (base : Word) (s : State) : State := invoke base 28 (entered s)

theorem outer_frame (s : State) :
    upperFrame s = ⟨s.sp - 48#64, 48⟩ := by
  change Region.mk (s.sp - 96#64 + 48#64) 48 = _
  congr 1
  bv_omega

theorem upper_valid {s : State} (valid : (frame s).Valid) : (upperFrame s).Valid :=
  regionSlice_valid (frame s) 48 48 valid (by change 96 ≤ 96; decide)

theorem outer_aligned {base : Word} (c : Call base) :
    (c.cpu.sp - 48#64) &&& 15#64 = 0#64 :=
  Crypto.Ed25519.PublicKey.ARM64.subAligned _ 48 (by have := c.stackNoWrap; omega)
    (by decide) (beq_iff_eq.mp c.alignedSP)

theorem invoke_link (base : Word) (off : Nat) (s : State) :
    (invoke base off s).readReg64 .lr = base + BitVec.ofNat 64 (off + 4) := by
  simp [invoke, State.readReg64, State.writeReg64, State.setPC, Arm64.RegFile.read,
    Arm64.RegFile.write]

theorem invoke_reg (base : Word) (off : Nat) (s : State) (r : BitVec 5) (notLink : r ≠ 30#5) :
    (invoke base off s).readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  simp [invoke, State.readReg64, State.writeReg64, State.setPC, Arm64.RegFile.read,
    Arm64.RegFile.write, notLink]

theorem invoke_live (base : Word) (off : Nat) (s : State) :
    (invoke base off s).status = s.status := rfl

theorem invoke_sp (base : Word) (off : Nat) (s : State) :
    (invoke base off s).sp = s.sp := by simp [invoke, State.setPC, State.writeReg64]

theorem outer_entry {base : Word} (c : Call base) :
    ∃ events, Replay (wrapper base) c.cpu enter events (entered c.cpu) ∧
      Path base c.cpu (events ++ [instructionObservation (branch 28) (entered c.cpu)]) (start base c.cpu) := by
  have writes (i : Fin 6) : c.cpu.mem.canWrite (c.cpu.sp - 48#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    have permitted := caller_region_write _ _ (upper_valid c.stackExtent)
      (fun p hp => c.writeFrame p (upper_member c.stackExtent hp)) (8 * i.val) 8
      (by change _ ≤ 48; have := i.isLt; omega)
    rwa [outer_frame] at permitted
  have effect : runDecoded enter c.cpu = entered c.cpu :=
    enter_effect c.cpu c.alignedSP (outer_aligned c) writes
  obtain ⟨events, replay, first⟩ := wrapper_path checked_fragments.1
    (by simpa using c.pc) c.wrapperLoaded ((congrArg State.status effect).trans c.live)
  rw [effect] at replay first
  have pc : (entered c.cpu).pc = base + BitVec.ofNat 64 28 := by rw [(entered_fields _).2.2.2.1, c.pc]
  exact ⟨events, replay, first.append (branch_path pc (.inl rfl) (first.keeps_code c.wrapperLoaded) c.live)⟩

theorem shared_disjoint {base : Word} (c : Call base) {p : Word}
    (shared : (scope base c.cpu).shared p) (stack : (frame c.cpu).Contains p) : False := by
  rcases shared with code | code | code | constant | a | b
  · exact c.stackWrapper p ⟨stack, code⟩
  · exact c.stackChild p ⟨stack, code⟩
  · exact c.stackScalar p ⟨stack, code⟩
  · exact c.stackPool p ⟨stack, constant⟩
  · exact c.stackLeft p ⟨stack, a⟩
  · exact c.stackRight p ⟨stack, b⟩

theorem first_ready {base : Word} (c : Call base) {trace}
    (entry : Path base c.cpu trace (start base c.cpu)) : Ready c 0 (start base c.cpu) := by
  have fields := entered_fields c.cpu
  refine ⟨rfl, entry.keeps_code c.childLoaded, entry.keeps_code c.scalarLoaded, c.live, ?_, ?_, ?_,
    beq_iff_eq.mpr (outer_aligned c), ?_, rfl, ?_⟩
  · simp only [lane, laneOffset, Fin.val_zero, Nat.mul_zero, Crypto.HMACSHA256.regionSlice,
      BitVec.add_zero, left]
    exact (invoke_reg base 28 (entered c.cpu) 0#5 (by decide)).trans fields.2.2.2.2.1
  · simp only [lane, laneOffset, Fin.val_zero, Nat.mul_zero, Crypto.HMACSHA256.regionSlice,
      BitVec.add_zero, right]
    exact (invoke_reg base 28 (entered c.cpu) 1#5 (by decide)).trans fields.2.2.2.2.2.1
  · simp only [lane, laneOffset, Fin.val_zero, Nat.mul_zero, Crypto.HMACSHA256.regionSlice,
      BitVec.add_zero, dst]
    exact (invoke_reg base 28 (entered c.cpu) 2#5 (by decide)).trans fields.2.2.2.2.2.2.1
  · rw [start, invoke_link]
    exact Crypto.BlsFp2SubStandard.ARM64.branch_align base c.alignedCode false
  · refine ⟨?_, entry.keeps_permissions⟩
    intro p held
    change c.cpu.mem.cells p = (savedMemory c.cpu).cells p
    symm
    unfold savedMemory
    exact writeWords_outside _ _ _ _ _ (by
      by_contra! hit
      have onFrame : (upperFrame c.cpu).Contains p := by
        let work : Region := upperFrame c.cpu
        have valid := upper_valid c.stackExtent
        have baseEq : work.base = c.cpu.sp - 48#64 := congrArg Region.base (outer_frame c.cpu)
        have deltaEq : work.base + (p - work.base) = p := by bv_omega
        have inRange : (p - work.base).toNat < work.bytes := by
          rw [baseEq]
          exact hit
        have offset : BitVec.ofNat 64 (p - work.base).toNat = p - work.base := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
        have member := caller_region_contains_offset work valid (p - work.base).toNat inRange
        rwa [offset, deltaEq] at member
      exact shared_disjoint c held (upper_member c.stackExtent onFrame))

end Crypto.BlsFp6SubStandard.ARM64
