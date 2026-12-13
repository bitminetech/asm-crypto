import Proofs.Poly1305.X86InitPath
import Proofs.Poly1305.Key
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.Poly1305.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset read8_of_cell)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.X86_64 (byteView byteView_read Environment Event ReportedAccess)
open Crypto.ChaCha20 (readBytes)
open Crypto.ChaCha20.X86_64 (execute returnInstr)

def stateRegion (s : Cpu) : Region := ⟨statePtr s, 64⟩
def keyRegion (s : Cpu) : Region := ⟨keyPtr s, 32⟩
def linkRegion (s : Cpu) : Region := ⟨linkPtr s, 8⟩
def initImageRegion (base : Val) : Region := ⟨base, initSize⟩

def initScope (base : Val) (s : Cpu) : BorrowScope where
  shared p := (keyRegion s).Contains p ∨ (linkRegion s).Contains p ∨ (initImageRegion base).Contains p
  exclusive p := (stateRegion s).Contains p

structure InitInvocation (base : Val) where
  cpu : Cpu
  pc : cpu.rip = base
  image : loaded initInstructions base cpu
  live : cpu.ms = none
  returnCanonical : canonical (cpu.mem.readSize .q (linkPtr cpu)) = true
  stackAligned : (linkPtr cpu).toNat % 16 = 8
  keyAligned : (keyPtr cpu).toNat % 8 = 0
  stateAligned : (statePtr cpu).toNat % 8 = 0
  keyExtent : (keyRegion cpu).Valid
  stateExtent : (stateRegion cpu).Valid
  linkExtent : (linkRegion cpu).Valid
  imageExtent : (initImageRegion base).Valid
  stateKey : (stateRegion cpu).Disjoint (keyRegion cpu)
  stateLink : (stateRegion cpu).Disjoint (linkRegion cpu)
  stateImage : (stateRegion cpu).Disjoint (initImageRegion base)
  authority : Authority
  grants : InitGrants base authority cpu

def InitInvocation.Environment {base : Val} (call : InitInvocation base) :=
  Crypto.X86_64.Environment (initScope base call.cpu)

private theorem InitInvocation.entry {base : Val} (call : InitInvocation base) : InitEntry call.cpu := by
  refine ⟨call.live, call.returnCanonical, ?_, ?_⟩
  · intro i j a b hi hj same
    change keyPtr call.cpu + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 a.val =
      statePtr call.cpu + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 b.val at same
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add] at same
    have first := caller_region_contains_offset _ call.keyExtent (8 * i + a.val) (by
      change 8 * i + a.val < 32
      have := a.isLt
      omega)
    have second := caller_region_contains_offset _ call.stateExtent (8 * j + b.val) (by
      change 8 * j + b.val < 64
      have := b.isLt
      omega)
    exact call.stateKey _ ⟨second, same ▸ first⟩
  · intro i
    apply caller_outside_delta (stateRegion call.cpu) call.stateExtent
    intro inside
    exact call.stateLink _ ⟨inside, caller_region_contains_offset _ call.linkExtent i.val i.isLt⟩

def stateLimb (s t : Cpu) (i : Nat) : Word := (byteView t.mem).read64 (statePtr s + BitVec.ofNat 64 (8 * i))

structure InitResult {base : Val} (call : InitInvocation base) (out : Cpu) : Prop where
  limbs : ∀ i < 8, stateLimb call.cpu out i = initWord (readKeyWords (byteView call.cpu.mem) (keyPtr call.cpu)) i
  clamped : packWords (stateLimb call.cpu out 3) (stateLimb call.cpu out 4) =
    EthLib.Cryptography.ChaCha20Poly1305.clampR (readBytes (byteView call.cpu.mem) (keyPtr call.cpu) 32)
  addend : packWords (stateLimb call.cpu out 6) (stateLimb call.cpu out 7) =
    EthLib.Base.ByteOrder.ofLE (Vector.ofFn fun i : Fin 16 =>
      (readBytes (byteView call.cpu.mem) (keyPtr call.cpu) 32)[16 + i.val]'(by omega))
  ethlib : InitializedEthLib (readBytes (byteView call.cpu.mem) (keyPtr call.cpu) 32)
    (packWords (stateLimb call.cpu out 3) (stateLimb call.cpu out 4))
    (packWords (stateLimb call.cpu out 6) (stateLimb call.cpu out 7))
  status : out.regs.get .rax = 0#64
  serialMemory : byteView (execute initProgram call.cpu).mem =
    initStateMemory (byteView call.cpu.mem) (statePtr call.cpu)
      (readKeyWords (byteView call.cpu.mem) (keyPtr call.cpu))
  returns : out.rip = call.cpu.mem.readSize .q (linkPtr call.cpu)
  stack : out.regs.get .rsp = call.cpu.regs.get .rsp + 8#64
  live : out.ms = none
  registers : ∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .rsp → out.regs.get r = call.cpu.regs.get r
  xmm : out.xmm = call.cpu.xmm
  fs : out.fsBase = call.cpu.fsBase
  gs : out.gsBase = call.cpu.gsBase
  mmx : out.mmx = call.cpu.mmx
  mxcsr : out.mxcsr = call.cpu.mxcsr
  unchanged : ∀ p, (initScope base call.cpu).protected p → ¬(stateRegion call.cpu).Contains p →
    out.mem.read p = call.cpu.mem.read p

attribute [local irreducible] initProgram initPrefix

private theorem return_context (s : Cpu) (live : s.ms = none) (valid : canonical (s.mem.readSize .q (linkPtr s)) = true) :
    (step returnInstr s).xmm = s.xmm ∧ (step returnInstr s).fsBase = s.fsBase ∧
      (step returnInstr s).gsBase = s.gsBase ∧ (step returnInstr s).mmx = s.mmx ∧ (step returnInstr s).mxcsr = s.mxcsr := by
  rw [Crypto.ChaCha20.X86_64.return_effect s (by simp [Cpu.stopped, live]) valid]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5700000 in
private theorem scheduled_init {base : Val} (call : InitInvocation base) (env : call.Environment) :
    ∃ out obs, Replay initInstructions base call.authority call.cpu initProgram obs (execute initProgram call.cpu) ∧
      ScheduledExecution initInstructions base call.authority env 0 call.cpu obs out ∧
      obs.length ≤ initProgram.length ∧ InitResult call out ∧
      ∀ e ∈ obs, CallAccess (initScope base call.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  have serial := init_serial call.cpu call.entry
  dsimp only at serial
  have code (i : Nat) (inside : i < Crypto.Keccak256.byteLength initInstructions) :
      (initScope base call.cpu).protected (base + BitVec.ofNat 64 i) := by
    have length : Crypto.Keccak256.byteLength initInstructions = initSize := by decide +kernel
    exact .inl (.inr (.inr (caller_region_contains_offset _ call.imageExtent i (by change i < initSize; rwa [← length]))))
  have imageLength : Crypto.Keccak256.byteLength initInstructions = initSize := by decide +kernel
  obtain ⟨obs, replay, allowed⟩ := init_replay_with_accesses call.cpu call.pc call.image call.live call.grants
    code
    (fun j hj => .inl (.inl (caller_region_contains_offset _ call.keyExtent j hj)))
    (fun j hj => .inl (.inr (.inl (caller_region_contains_offset _ call.linkExtent j hj))))
    (fun j hj => caller_region_contains_offset _ call.stateExtent j hj)
    (fun j hj writable => call.stateImage _ ⟨writable, caller_region_contains_offset _ call.imageExtent j
      (by simpa only [imageLength] using hj)⟩)
  obtain ⟨m, scheduled, same⟩ := replay.scheduled_accesses env allowed code 0 call.cpu.mem (KeepsBorrowed.refl _ _)
  let final := execute initProgram call.cpu
  let out : Cpu := {final with mem := m}
  have limb (i : Nat) (hi : i < 8) : stateLimb call.cpu out i =
      initWord (readKeyWords (byteView call.cpu.mem) (keyPtr call.cpu)) i := by
    trans stateLimb call.cpu final i
    · apply read64_eq_of_cells
      intro j
      have h := caller_region_contains_offset _ call.stateExtent (8 * i + j.val) (by
        change 8 * i + j.val < 64
        have := j.isLt
        omega)
      change (stateRegion call.cpu).Contains (statePtr call.cpu + BitVec.ofNat 64 (8 * i + j.val)) at h
      rw [BitVec.ofNat_add, ← BitVec.add_assoc] at h
      have mem := same _ (.inr h)
      change m.read _ = final.mem.read _ at mem
      simp only [out, byteView, Arm64.Memory.ofFn, mem]
    · change (byteView final.mem).read64 _ = _
      rw [serial.1]
      exact initStateMemory_limb _ _ _ i hi
  have finish : final = step returnInstr (execute initPrefix call.cpu) := by
    simp only [final, initProgram, execute, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have returnTarget : canonical ((execute initPrefix call.cpu).mem.readSize .q (linkPtr (execute initPrefix call.cpu))) = true := by
    have ep := init_prefix_registers call.cpu call.live
    have link : linkPtr (execute initPrefix call.cpu) = linkPtr call.cpu := ep.2.2.1 _ (by decide) (by decide)
    rw [link, Crypto.X86_64.byteView_read64, init_memory call.cpu call.live call.entry.separateKey]
    have keep : (initStateMemory (byteView call.cpu.mem) (statePtr call.cpu)
      (readKeyWords (byteView call.cpu.mem) (keyPtr call.cpu))).read64 (linkPtr call.cpu) =
        (byteView call.cpu.mem).read64 (linkPtr call.cpu) := by
      apply read64_eq_of_cells
      exact fun i => initStateMemory_frame _ _ _ _ (call.entry.separateReturn i)
    change canonical ((initStateMemory (byteView call.cpu.mem) (statePtr call.cpu)
      (readKeyWords (byteView call.cpu.mem) (keyPtr call.cpu))).read64 (linkPtr call.cpu)) = true
    rw [keep, ← Crypto.X86_64.byteView_read64]
    exact call.returnCanonical
  have preContext := init_prefix_registers call.cpu call.live
  have postContext := return_context _ preContext.2.1 returnTarget
  rw [← finish] at postContext
  obtain ⟨xmm, fs, gs, mmx, mxcsr⟩ := preContext.2.2.2
  obtain ⟨xmm', fs', gs', mmx', mxcsr'⟩ := postContext
  have clamped : packWords (stateLimb call.cpu out 3) (stateLimb call.cpu out 4) =
      EthLib.Cryptography.ChaCha20Poly1305.clampR (readBytes (byteView call.cpu.mem) (keyPtr call.cpu) 32) := by
    rw [limb 3 (by decide), limb 4 (by decide)]
    exact readKeyWords_clamp _ _
  have addend : packWords (stateLimb call.cpu out 6) (stateLimb call.cpu out 7) =
      EthLib.Base.ByteOrder.ofLE (Vector.ofFn fun i : Fin 16 =>
        (readBytes (byteView call.cpu.mem) (keyPtr call.cpu) 32)[16 + i.val]'(by omega)) := by
    rw [limb 6 (by decide), limb 7 (by decide)]
    exact readKeyWords_addend _ _
  have status : out.regs.get .rax = 0#64 := by
    change final.regs.get .rax = 0#64
    rw [finish, Crypto.ChaCha20.X86_64.return_effect _
      (by simp [Cpu.stopped, preContext.2.1]) returnTarget]
    simpa (config := {decide := true}) only [Regs.get_set_ne] using
      init_prefix_status call.cpu call.live
  refine ⟨out, obs, replay, ?_, replay.event_count.le,
    ⟨limb, clamped, addend, initialized_ethlib _ _ _ clamped addend, status, serial.1, serial.2.1, serial.2.2.1, serial.2.2.2.1, serial.2.2.2.2,
      xmm'.trans xmm, fs'.trans fs, gs'.trans gs, mmx'.trans mmx, mxcsr'.trans mxcsr, ?_⟩,
    allowed⟩
  · have sameStart : {call.cpu with mem := call.cpu.mem} = call.cpu := by cases call.cpu; rfl
    rw [sameStart] at scheduled
    exact scheduled
  · intro a held outside
    have exterior := caller_outside_delta _ call.stateExtent a outside
    have before := initStateMemory_frame (byteView call.cpu.mem) (statePtr call.cpu)
      (readKeyWords (byteView call.cpu.mem) (keyPtr call.cpu)) a exterior
    have stored : byteView final.mem = initStateMemory (byteView call.cpu.mem) (statePtr call.cpu)
        (readKeyWords (byteView call.cpu.mem) (keyPtr call.cpu)) := serial.1
    rw [← stored] at before
    have bytes := read8_of_cell a before
    simp only [byteView_read] at bytes
    exact (same a held).trans bytes

def initSpecification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := InitInvocation
  Environment := InitInvocation.Environment
  Profile := fun _ => Unit
  scope := fun {base} call => initScope base call.cpu
  accesses := fun e => [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess := fun env => env.event
  permittedEnvironment := fun env => env.permitted
  result := InitResult
  stepBound := fun _ => initProgram.length
  scheduled := fun {base} call env obs out => ScheduledExecution initInstructions base call.authority env 0 call.cpu obs out
  costed := fun {base} call env _ obs out cost =>
    ScheduledExecution initInstructions base call.authority env 0 call.cpu obs out ∧ cost = obs.length
  samePublic a b := SameInitAddresses a.cpu b.cpu ∧ a.cpu.mem.readSize .q (linkPtr a.cpu) = b.cpu.mem.readSize .q (linkPtr b.cpu)

namespace poly1305_init

def requirements : Stateless.Requirements := initSpecification.requirements

theorem equal : Stateless.Equal requirements := by
  refine initSpecification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base call env
    obtain ⟨out, events, _, native, bound, result, allowed⟩ := scheduled_init call env
    exact ⟨out, events, native, bound, result, fun e he access ha =>
      (List.mem_singleton.mp ha).symm ▸ allowed e he⟩
  · intro base a b envA envB same _
    obtain ⟨outA, obsA, serialA, actualA, _, _, _⟩ := scheduled_init a envA
    obtain ⟨outB, obsB, serialB, actualB, _, _, _⟩ := scheduled_init b envB
    rw [← init_public_trace serialA serialB same.1] at actualB
    exact ⟨outA, outB, obsA, obsA.length, ⟨actualA, rfl⟩, ⟨actualB, rfl⟩⟩
  · intro base call env profile events out cost h
    exact h.1

end poly1305_init
end Crypto.Poly1305.X86_64
