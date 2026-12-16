import Proofs.KzgExtendedCells.ARMAfter
set_option autoImplicit false

namespace Crypto.Kzg.ExtendedCells.ARM64

open Arm64
open Crypto.ARM64.Imported (InstructionObservation instructionObservation runDecoded dataAccesses)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append save_code_events frameEnterEvents
  enter_code enteredState)
open Crypto.Kzg.FrPow.ARM64 (SaveGrants)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted call_state)
open Crypto.X25519.Mul.ARM64 (mov movz)
open Crypto.ChaCha20.ARM64 (execute)


set_option maxHeartbeats 2400000
set_option maxRecDepth 30000
open Crypto.ARM64.Imported (caller_region_contains_offset observedAccessEvent)
open Crypto.Baseline (CallAccess)
def initOut (s : State) := (s.writeReg64 .x22 8192).advancePC
def initTrace (base sp : Word) := [straightObs (base + 132) sp]

theorem init_path {base : Word} {s : State} (pc : s.pc = base + 132#64)
    (loaded : (imageAt base .wrapper).CodeLoaded s.mem) (live : s.status = .Running) :
    LinkedExecution (imageAt base) s (initTrace base s.sp) (initOut s) := by
  have head := straight init_checked pc loaded (by rw [init_effect];exact live)
  have events : decodedEvents initEncode s = [straightObs s.pc s.sp] := rfl
  rw [init_effect,events,pc] at head
  exact head

def nextOut (u : State) := (advanced u).setPC
  (if u.readReg64 .x22 - 1 = 0 then u.pc + 16 else u.pc - 12)
def nextTrace (base sp dest : Word) :=
  [straightObs (base+148) sp,straightObs (base+152) sp,straightObs (base+156) sp,
    ⟨base+160,dest,sp,sp,[]⟩]

theorem nextAfter (u : State) : execute encodeBranch (advanced u) = nextOut u := by
  rw [next_branch]
  have ctr : (advanced u).readReg64 .x22 = u.readReg64 .x22 - 1 := rfl
  have atPC : (advanced u).pc = u.pc + 12 := rfl
  simp only [ctr,atPC,nextOut,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  rfl

theorem next_path {base : Word} {u : State} (pc : u.pc = base + 148#64)
    (loaded : (imageAt base .wrapper).CodeLoaded u.mem) (live : u.status = .Running) :
    LinkedExecution (imageAt base) u (nextTrace base u.sp (nextOut u).pc) (nextOut u) := by
  have head := straight next_checked pc loaded (by rw [next_effect];exact live)
  have events : decodedEvents nextEncode u =
      [straightObs u.pc u.sp,straightObs (u.pc + 4) u.sp,straightObs (u.pc + 4 + 4) u.sp] := rfl
  rw [next_effect,events,pc] at head
  have pos : (advanced u).pc = base + BitVec.ofNat 64 160 := by
    change u.pc + 12#64 = _
    rw [pc,BitVec.add_assoc];rfl
  have tail := jump next_decoded (.localStep (by decide)) pos (by decide) (head.keeps_code loaded) live
    (by rw [nextAfter];exact live)
  have event : instructionObservation encodeBranch (advanced u) =
      ⟨base+160,(nextOut u).pc,u.sp,u.sp,[]⟩ := by
    unfold instructionObservation
    change InstructionObservation.mk (advanced u).pc (execute encodeBranch (advanced u)).pc
      u.sp (execute encodeBranch (advanced u)).sp [] = _
    rw [nextAfter,pos]
    rfl
  rw [event,nextAfter] at tail
  have path := head.append tail
  simp only [BitVec.add_assoc] at path
  exact path

theorem init_owned {base : Word} {s : State} (c : Invocation base s)
    (sp : Word) : ∀ e ∈ initTrace base sp, CallAccess (scope base s) (observedAccessEvent e) := by
  intro e member
  have code (offset : Nat) (fit : offset + 4 ≤ 192) (p : Word)
      (hit : (observedAccessEvent ⟨base + BitVec.ofNat 64 offset, e.nextPC, sp, sp, []⟩).reads p) :
      (scope base s).protected p := by
    obtain ⟨i, hi, rfl⟩ : ∃ i, i < 4 ∧ p = base + BitVec.ofNat 64 offset + BitVec.ofNat 64 i := by
      rcases hit with hit | ⟨a, hx, _⟩
      · exact hit
      · contradiction
    have listed : codeRegion base ∈ fixedRegions base s := List.mem_cons_self
    refine .inl ⟨_, listed, ?_⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ (c.fixedValid _ listed) _ (by change offset + i < 192; omega)
  simp only [initTrace, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl
  · exact ⟨code 132 (by decide), by simp [observedAccessEvent, straightObs], fun _ h => h.elim, fun _ h => h.elim⟩

theorem next_owned {base : Word} {s : State} (c : Invocation base s)
    (sp dest : Word) : ∀ e ∈ nextTrace base sp dest, CallAccess (scope base s) (observedAccessEvent e) := by
  intro e member
  have code (offset : Nat) (fit : offset + 4 ≤ 192) (p : Word)
      (hit : (observedAccessEvent ⟨base + BitVec.ofNat 64 offset, e.nextPC, sp, sp, []⟩).reads p) :
      (scope base s).protected p := by
    obtain ⟨i, hi, rfl⟩ : ∃ i, i < 4 ∧ p = base + BitVec.ofNat 64 offset + BitVec.ofNat 64 i := by
      rcases hit with hit | ⟨a, hx, _⟩
      · exact hit
      · contradiction
    have listed : codeRegion base ∈ fixedRegions base s := List.mem_cons_self
    refine .inl ⟨_, listed, ?_⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ (c.fixedValid _ listed) _ (by change offset + i < 192; omega)
  simp only [nextTrace, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact ⟨code 148 (by decide), by simp [observedAccessEvent, straightObs], fun _ h => h.elim, fun _ h => h.elim⟩
  · exact ⟨code 152 (by decide), by simp [observedAccessEvent, straightObs], fun _ h => h.elim, fun _ h => h.elim⟩
  · exact ⟨code 156 (by decide), by simp [observedAccessEvent, straightObs], fun _ h => h.elim, fun _ h => h.elim⟩
  · exact ⟨code 160 (by decide), by simp [observedAccessEvent, straightObs], fun _ h => h.elim, fun _ h => h.elim⟩

end Crypto.Kzg.ExtendedCells.ARM64
