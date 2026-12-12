import Proofs.Ed25519Expand.ARM64Child
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.Ed25519.Expand.ARM64

open Crypto.Baseline
open Crypto.ARM64.Imported (CPUProjection InstructionObservation BorrowEnvironment observedAccessEvent
  caller_region_contains_offset caller_region_read read8_of_cell)
open Crypto.Ed25519.PublicKey.ARM64 (LinkedReplay)
open Crypto.HMACSHA256 (BorrowedNative regionSlice stackRegion_slice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.Keccak256 (machineAuthority)
open Crypto.Reference.Ed25519ExpandRFC (reference)
open Crypto.Reference.SHA512Block (Word)
open Crypto.SHA512Final.ARM64 (FramedSchedule)
open Crypto.SHA512Blocks.ARM64.Caller (OrdinaryABI)
open Crypto.SHA512OneShot (memoryView)
open Crypto.SHA512OneShot.ARM64 (native_observed_schedule)

def Invocation.env {base profile} (c : Invocation base profile) :=
  BorrowEnvironment c.memory.scope (fun _ => True)

structure Invocation.PubliclyAgrees {base profile} (a b : Invocation base profile) : Prop where
  stack : a.cpu.sp = b.cpu.sp
  input : a.cpu.readReg64 .x0 = b.cpu.readReg64 .x0
  output : a.cpu.readReg64 .x1 = b.cpu.readReg64 .x1
  link : a.cpu.readReg64 .lr = b.cpu.readReg64 .lr

structure NativeResult {base profile} (c : Invocation base profile) (out : Arm64.State) : Prop where
  abi : OrdinaryABI c.cpu out
  vectors : out.vregs = c.cpu.vregs
  scalar : ∀ i : Fin 32, out.mem.read8 (c.cpu.readReg64 .x1 + BitVec.ofNat 64 i.val) =
    (reference c.seed).1[i.val].toBitVec
  noncePrefix : ∀ i : Fin 32, out.mem.read8 (c.cpu.readReg64 .x1 + BitVec.ofNat 64 (32 + i.val)) =
    (reference c.seed).2[i.val].toBitVec
  shared : ∀ p, c.memory.scope.shared p → out.mem.cells p = c.cpu.mem.cells p

def specification (profile : LinkProfile) : BorrowedNative where
  State := Arm64.State
  Event := InstructionObservation
  Call := fun base => Invocation base profile
  Environment := Invocation.env
  Profile := fun _ => Unit
  scope := fun c => c.memory.scope
  accesses event := [observedAccessEvent event]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.accesses tick state trivial
  result := NativeResult
  stepBound _ := 35393
  scheduled := fun c env events out => ∀ fpcr, FramedSchedule env 0 ⟨c.cpu, fpcr⟩ events ⟨out, fpcr⟩
  costed := fun c env _ events out units =>
    (∀ fpcr, FramedSchedule env 0 ⟨c.cpu, fpcr⟩ events ⟨out, fpcr⟩) ∧ units = events.length ∧ units ≤ 35393
  samePublic := Invocation.PubliclyAgrees

private theorem outputDifferent (p : Word) (i : Fin 64) (k : Nat) (small : k < 64)
    (different : i.val ≠ k) : p + BitVec.ofNat 64 i.val ≠ p + BitVec.ofNat 64 k := by
  intro eq
  have offsets := congrArg (fun v : Word => v - p) eq
  change p + BitVec.ofNat 64 i.val - p = p + BitVec.ofNat 64 k - p at offsets
  rw [BitVec.add_comm p, BitVec.add_sub_cancel, BitVec.add_comm p, BitVec.add_sub_cancel] at offsets
  have value := congrArg BitVec.toNat offsets
  have bound := i.isLt
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i.val < 2^64),
    Nat.mod_eq_of_lt (by omega : k < 2^64)] at value
  exact different value

private def Invocation.matchedEntry {base profile} (c : Invocation base profile) :
    MatchedEntry profile base c.view c.seed := by
  refine ⟨machineAuthority c.child.mem, c.frame, c.header, c.payload, c.pc, c.live, c.code,
    c.admittedChild, c.physicalChild, ?_, ?_, ?_, ?_⟩
  · intro off here
    simp only [List.mem_cons, List.not_mem_nil, or_false] at here
    have low := caller_region_contains_offset c.memory.output c.layout.outputValid 0 (by change 0 < 64; decide)
    have high := caller_region_contains_offset c.memory.output c.layout.outputValid 31 (by change 31 < 64; decide)
    rcases here with rfl | rfl
    · exact ⟨c.memory.readOne c.layout _ _ (.inr (.inr (.inl ⟨BitVec.add_zero _, low⟩))),
        c.memory.writeOne c.layout _ _ (.inl low)⟩
    · exact ⟨c.memory.readOne c.layout _ _ (.inr (.inr (.inr ⟨rfl, high⟩))),
        c.memory.writeOne c.layout _ _ (.inl high)⟩
  · intro i
    let saved := regionSlice c.memory.frame 1120 96
    have frameAddress : saved.base = c.view.sp - 96#64 :=
      congrArg Region.base (stackRegion_slice c.view.sp 1216 1120 96 (by decide))
    rw [← frameAddress]
    exact caller_region_read _ saved (regionSlice_valid _ _ _ c.layout.frameValid (by change _ ≤ 1216; decide))
      (fun p hit => c.memory.readOne c.layout _ p
        (.inr (.inl (regionSlice_inside _ _ _ c.layout.frameValid (by change _ ≤ 1216; decide) p hit)))) _ _
      (by change 8 * i.val + 8 ≤ 96; have := i.isLt; omega)
  · intro i j
    let saved := regionSlice c.memory.frame 1120 96
    let p := c.view.sp - 96#64 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val
    have frameAddress : saved.base = c.view.sp - 96#64 :=
      congrArg Region.base (stackRegion_slice c.view.sp 1216 1120 96 (by decide))
    have inSaved : saved.Contains p := by
      have byte := caller_region_contains_offset saved
        (regionSlice_valid _ _ _ c.layout.frameValid (by change _ ≤ 1216; decide)) (8 * i.val + j.val) (by
          change 8 * i.val + j.val < 96
          have := i.isLt
          have := j.isLt
          omega)
      simpa only [p, BitVec.ofNat_add, ← BitVec.add_assoc, frameAddress] using byte
    have inFrame := regionSlice_inside _ _ _ c.layout.frameValid (by change _ ≤ 1216; decide) p inSaved
    rintro (output | frame)
    · exact c.layout.outputFrame p ⟨c.childRegions.2.1 ▸ output, inFrame⟩
    · exact regionSlices_disjoint _ 0 1056 1120 96 c.layout.frameValid (by decide) (by change _ ≤ 1216; decide) p
        ⟨c.childRegions.2.2.1 ▸ frame, inSaved⟩
  · intro i low high
    exact ⟨by simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using outputDifferent (c.view.readReg64 .x1) i 0 (by decide) low,
      outputDifferent _ i 31 (by decide) high⟩

private theorem lift_native {base profile} (c : Invocation base profile) (env : c.env)
    {viewOut events} (p : LinkedReplay c.view events viewOut) (result : MatchedResult c.view viewOut c.seed) :
    ∃ out, (specification profile).scheduled c env events out ∧ NativeResult c out := by
  have project (s : Arm64.State) (m : Arm64.Memory) : CPUProjection (s.setMem m) = CPUProjection s := by cases s; rfl
  have projection : CPUProjection c.view = CPUProjection c.cpu := project _ _
  obtain ⟨out, run, cells, abi, vectors, preserved⟩ := native_observed_schedule c.memory.stable
    (c.memory.scoped c.layout) p (c.memory.scoped c.layout c.cpu.mem) env 0 c.cpu projection
    (fun _ _ => rfl) c.grants result.abi
  have outputData (j : Nat) (fits : j < 64) :
      out.mem.read8 (c.cpu.readReg64 .x1 + BitVec.ofNat 64 j) =
        viewOut.mem.read8 (c.cpu.readReg64 .x1 + BitVec.ofNat 64 j) :=
    (read8_of_cell _ (cells _ (.inr (.inl
      (caller_region_contains_offset c.memory.output c.layout.outputValid j fits))))).symm
  exact ⟨out, run, ⟨abi, vectors, fun i => (outputData i.val (by have := i.isLt; omega)).trans (result.scalar i),
    fun i => (outputData (32 + i.val) (by have := i.isLt; omega)).trans (result.noncePrefix i),
    fun p h => preserved p h (c.memory.noSharedWrite c.layout p h)⟩⟩

private theorem complete (profile : LinkProfile) : (specification profile).Complete := by
  intro base call env
  obtain ⟨events, u, _, trace, _, result, _, count⟩ :=
    expand_matched call.matchedEntry call.matchedEntry rfl rfl rfl rfl
  obtain ⟨out, scheduled, residual⟩ := lift_native call env trace result
  refine ⟨out, events, scheduled, count, residual, ?_⟩
  intro event seen access member
  exact (List.mem_singleton.mp member).symm ▸
    trace.borrowed_accesses (call.memory.scoped call.layout call.cpu.mem) event seen

private theorem timing (profile : LinkProfile) : (specification profile).Timing := by
  intro base a b envA envB same _
  obtain ⟨events, u, v, traceA, traceB, resultA, resultB, count⟩ :=
    expand_matched a.matchedEntry b.matchedEntry same.stack same.input same.output same.link
  obtain ⟨outA, runA, _⟩ := lift_native a envA traceA resultA
  obtain ⟨outB, runB, _⟩ := lift_native b envB traceB resultB
  exact ⟨outA, outB, events, events.length, ⟨runA, rfl, count⟩, ⟨runB, rfl, count⟩⟩

namespace ed25519_expand

def requirements (profile : LinkProfile) : Stateless.Requirements := (specification profile).requirements

theorem equal (profile : LinkProfile) : Stateless.Equal (requirements profile) :=
  (specification profile).equal (complete profile) (timing profile) (fun _ => ()) (fun h => h.1)

end ed25519_expand
end Crypto.Ed25519.Expand.ARM64
