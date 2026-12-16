import Proofs.KzgExtendedCells.ARMIteration
import Proofs.HMACSHA256.ARM64FrameTrace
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

def straightObs (pc sp : Word) : InstructionObservation := ⟨pc, pc + 4#64, sp, sp, []⟩


set_option maxHeartbeats 800000
set_option maxRecDepth 13000


open Crypto.ARM64.Imported (caller_region_contains_offset observedAccessEvent)
open Crypto.Baseline (CallAccess)
set_option maxHeartbeats 1300000
set_option maxRecDepth 16000

def powerEntry (base : Word) (s : State) := ((stagedRoots s).writeReg64 .lr (base + 96#64)).setPC (rootsBase base)
def rootsCode := prepareRoots ++ [rootsCall]
def rootsTrace (base sp : Word) : List InstructionObservation :=
  [straightObs (base + 80#64) sp, straightObs (base + 84#64) sp, straightObs (base + 88#64) sp, ⟨base + 92#64,rootsBase base,sp,sp,[]⟩]

theorem roots_path {base : Word} {s : State} (pc : s.pc = base + 80#64)
    (loaded : (imageAt base .wrapper).CodeLoaded s.mem) (live : s.status = .Running) :
    LinkedExecution (imageAt base) s (rootsTrace base s.sp) (powerEntry base s) := by
  have effect := prepare_roots_effect s
  have head := straight roots_checked pc loaded (by rw [effect];exact live)
  rw [effect] at head
  have site : (stagedRoots s).pc = base + BitVec.ofNat 64 92 := by
    change s.pc + 12#64 = _
    rw [pc,BitVec.add_assoc]
    rfl
  have edge : execute rootsCall (stagedRoots s) = powerEntry base s := by
    rw [rootsCall,call_state,site,BitVec.add_assoc,BitVec.add_assoc]
    rfl
  have tail := jump roots_decoded (.call _) site (by decide) (head.keeps_code loaded) live (by rw [edge];exact live)
  rw [edge] at tail
  have path := head.append tail
  have trace : decodedEvents prepareRoots s = [straightObs (s.pc) s.sp, straightObs (s.pc + 4#64) s.sp, straightObs (s.pc + 4#64 + 4#64) s.sp] := rfl
  have final : instructionObservation rootsCall (stagedRoots s) =
      ⟨base + 92#64,rootsBase base,s.sp,s.sp,[]⟩ := by
    unfold instructionObservation
    rw [site]
    change InstructionObservation.mk _ (execute rootsCall (stagedRoots s)).pc _ (execute rootsCall (stagedRoots s)).sp _ = _
    rw [edge]
    rfl
  rw [trace,final,pc] at path
  simp only [BitVec.add_assoc] at path
  exact path

theorem roots_owned {base : Word} {s : State} (c : Invocation base s)
    (sp : Word) : ∀ e ∈ rootsTrace base sp, CallAccess (scope base s) (observedAccessEvent e) := by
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
  simp only [rootsTrace, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact ⟨code 80 (by decide), by simp [observedAccessEvent, straightObs], fun _ h => h.elim, fun _ h => h.elim⟩
  · exact ⟨code 84 (by decide), by simp [observedAccessEvent, straightObs], fun _ h => h.elim, fun _ h => h.elim⟩
  · exact ⟨code 88 (by decide), by simp [observedAccessEvent, straightObs], fun _ h => h.elim, fun _ h => h.elim⟩
  · exact ⟨code 92 (by decide), by simp [observedAccessEvent], fun _ h => h.elim, fun _ h => h.elim⟩

def fftEntry (base : Word) (s : State) := ((readyFft s).writeReg64 .lr (base + 116#64)).setPC (fftBase base)
def fftCode := prepareFft ++ [fftCall]
def fftTrace (base sp : Word) : List InstructionObservation :=
  [straightObs (base + 96#64) sp, straightObs (base + 100#64) sp, straightObs (base + 104#64) sp, straightObs (base + 108#64) sp, ⟨base + 112#64,fftBase base,sp,sp,[]⟩]

theorem fft_path {base : Word} {s : State} (pc : s.pc = base + 96#64)
    (loaded : (imageAt base .wrapper).CodeLoaded s.mem) (live : s.status = .Running) :
    LinkedExecution (imageAt base) s (fftTrace base s.sp) (fftEntry base s) := by
  have effect := prepare_fft_effect s
  have head := straight fft_checked pc loaded (by rw [effect];exact live)
  rw [effect] at head
  have site : (readyFft s).pc = base + BitVec.ofNat 64 112 := by
    change s.pc + 16#64 = _
    rw [pc,BitVec.add_assoc]
    rfl
  have edge : execute fftCall (readyFft s) = fftEntry base s := by
    rw [fftCall,call_state,site,BitVec.add_assoc,BitVec.add_assoc]
    rfl
  have tail := jump fft_decoded (.call _) site (by decide) (head.keeps_code loaded) live (by rw [edge];exact live)
  rw [edge] at tail
  have path := head.append tail
  have trace : decodedEvents prepareFft s = [straightObs (s.pc) s.sp, straightObs (s.pc + 4#64) s.sp, straightObs (s.pc + 4#64 + 4#64) s.sp, straightObs (s.pc + 4#64 + 4#64 + 4#64) s.sp] := rfl
  have final : instructionObservation fftCall (readyFft s) =
      ⟨base + 112#64,fftBase base,s.sp,s.sp,[]⟩ := by
    unfold instructionObservation
    rw [site]
    change InstructionObservation.mk _ (execute fftCall (readyFft s)).pc _ (execute fftCall (readyFft s)).sp _ = _
    rw [edge]
    rfl
  rw [trace,final,pc] at path
  simp only [BitVec.add_assoc] at path
  exact path

theorem fft_owned {base : Word} {s : State} (c : Invocation base s)
    (sp : Word) : ∀ e ∈ fftTrace base sp, CallAccess (scope base s) (observedAccessEvent e) := by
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
  simp only [fftTrace, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact ⟨code 96 (by decide), by simp [observedAccessEvent, straightObs], fun _ h => h.elim, fun _ h => h.elim⟩
  · exact ⟨code 100 (by decide), by simp [observedAccessEvent, straightObs], fun _ h => h.elim, fun _ h => h.elim⟩
  · exact ⟨code 104 (by decide), by simp [observedAccessEvent, straightObs], fun _ h => h.elim, fun _ h => h.elim⟩
  · exact ⟨code 108 (by decide), by simp [observedAccessEvent, straightObs], fun _ h => h.elim, fun _ h => h.elim⟩
  · exact ⟨code 112 (by decide), by simp [observedAccessEvent], fun _ h => h.elim, fun _ h => h.elim⟩

def reversalEntry (base : Word) (s : State) := ((readyReversal s).writeReg64 .lr (base + 132#64)).setPC (reversalBase base)
def reversalCode := prepareReversal ++ [reversalCall]
def reversalTrace (base sp : Word) : List InstructionObservation :=
  [straightObs (base + 116#64) sp, straightObs (base + 120#64) sp, straightObs (base + 124#64) sp, ⟨base + 128#64,reversalBase base,sp,sp,[]⟩]

theorem reversal_path {base : Word} {s : State} (pc : s.pc = base + 116#64)
    (loaded : (imageAt base .wrapper).CodeLoaded s.mem) (live : s.status = .Running) :
    LinkedExecution (imageAt base) s (reversalTrace base s.sp) (reversalEntry base s) := by
  have effect := prepare_reversal_effect s
  have head := straight reversal_checked pc loaded (by rw [effect];exact live)
  rw [effect] at head
  have site : (readyReversal s).pc = base + BitVec.ofNat 64 128 := by
    change s.pc + 12#64 = _
    rw [pc,BitVec.add_assoc]
    rfl
  have edge : execute reversalCall (readyReversal s) = reversalEntry base s := by
    rw [reversalCall,call_state,site,BitVec.add_assoc,BitVec.add_assoc]
    rfl
  have tail := jump reversal_decoded (.call _) site (by decide) (head.keeps_code loaded) live (by rw [edge];exact live)
  rw [edge] at tail
  have path := head.append tail
  have trace : decodedEvents prepareReversal s = [straightObs (s.pc) s.sp, straightObs (s.pc + 4#64) s.sp, straightObs (s.pc + 4#64 + 4#64) s.sp] := rfl
  have final : instructionObservation reversalCall (readyReversal s) =
      ⟨base + 128#64,reversalBase base,s.sp,s.sp,[]⟩ := by
    unfold instructionObservation
    rw [site]
    change InstructionObservation.mk _ (execute reversalCall (readyReversal s)).pc _ (execute reversalCall (readyReversal s)).sp _ = _
    rw [edge]
    rfl
  rw [trace,final,pc] at path
  simp only [BitVec.add_assoc] at path
  exact path

theorem reversal_owned {base : Word} {s : State} (c : Invocation base s)
    (sp : Word) : ∀ e ∈ reversalTrace base sp, CallAccess (scope base s) (observedAccessEvent e) := by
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
  simp only [reversalTrace, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact ⟨code 116 (by decide), by simp [observedAccessEvent, straightObs], fun _ h => h.elim, fun _ h => h.elim⟩
  · exact ⟨code 120 (by decide), by simp [observedAccessEvent, straightObs], fun _ h => h.elim, fun _ h => h.elim⟩
  · exact ⟨code 124 (by decide), by simp [observedAccessEvent, straightObs], fun _ h => h.elim, fun _ h => h.elim⟩
  · exact ⟨code 128 (by decide), by simp [observedAccessEvent], fun _ h => h.elim, fun _ h => h.elim⟩

def encodeEntry (base : Word) (s : State) := ((readyEncode s).writeReg64 .lr (base + 148#64)).setPC (encodeBase base)
def encodeCode := prepareEncode ++ [encodeCall]
def encodeTrace (base sp : Word) : List InstructionObservation :=
  [straightObs (base + 136#64) sp, straightObs (base + 140#64) sp, ⟨base + 144#64,encodeBase base,sp,sp,[]⟩]

theorem encode_path {base : Word} {s : State} (pc : s.pc = base + 136#64)
    (loaded : (imageAt base .wrapper).CodeLoaded s.mem) (live : s.status = .Running) :
    LinkedExecution (imageAt base) s (encodeTrace base s.sp) (encodeEntry base s) := by
  have effect := prepare_encode_effect s
  have head := straight encode_checked pc loaded (by rw [effect];exact live)
  rw [effect] at head
  have site : (readyEncode s).pc = base + BitVec.ofNat 64 144 := by
    change s.pc + 8#64 = _
    rw [pc,BitVec.add_assoc]
    rfl
  have edge : execute encodeCall (readyEncode s) = encodeEntry base s := by
    rw [encodeCall,call_state,site,BitVec.add_assoc,BitVec.add_assoc]
    rfl
  have tail := jump encode_decoded (.call _) site (by decide) (head.keeps_code loaded) live (by rw [edge];exact live)
  rw [edge] at tail
  have path := head.append tail
  have trace : decodedEvents prepareEncode s = [straightObs (s.pc) s.sp, straightObs (s.pc + 4#64) s.sp] := rfl
  have final : instructionObservation encodeCall (readyEncode s) =
      ⟨base + 144#64,encodeBase base,s.sp,s.sp,[]⟩ := by
    unfold instructionObservation
    rw [site]
    change InstructionObservation.mk _ (execute encodeCall (readyEncode s)).pc _ (execute encodeCall (readyEncode s)).sp _ = _
    rw [edge]
    rfl
  rw [trace,final,pc] at path
  simp only [BitVec.add_assoc] at path
  exact path

theorem encode_owned {base : Word} {s : State} (c : Invocation base s)
    (sp : Word) : ∀ e ∈ encodeTrace base sp, CallAccess (scope base s) (observedAccessEvent e) := by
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
  simp only [encodeTrace, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact ⟨code 136 (by decide), by simp [observedAccessEvent, straightObs], fun _ h => h.elim, fun _ h => h.elim⟩
  · exact ⟨code 140 (by decide), by simp [observedAccessEvent, straightObs], fun _ h => h.elim, fun _ h => h.elim⟩
  · exact ⟨code 144 (by decide), by simp [observedAccessEvent], fun _ h => h.elim, fun _ h => h.elim⟩

end Crypto.Kzg.ExtendedCells.ARM64
