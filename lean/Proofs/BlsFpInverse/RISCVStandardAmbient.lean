import Proofs.BlsFpInverse.RISCVStandardEqual
import Proofs.Poly1305.RISCV64MacTrace
import Proofs.BlsFpSqrt.RISCVStandardPowerView

set_option maxRecDepth 100000

namespace Crypto.BlsFpInverse.RISCV64.Standard.Ambient

open Crypto.Baseline Crypto.RISCV64.SailPort
open Crypto.BlsFpInverse.Standard
open Crypto.BlsFpSqrt.RISCV64.Standard (restore_poly restore_power)
open Crypto.Poly1305.RISCV64 (loaded Replay execute)
open Crypto.BlsFpPow.RISCV64.Standard (ReadSame)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.SHA512Block.RISCV64 (SegmentAccess)
open EthLib.Base.ByteOrder (ofLE ofLE_toLE toLE)
open Crypto.RISCV64 (Addr CPU Reg Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpPow.RISCV64.Standard (Window)
open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.RISCV64 (loaded)
open Crypto.ARM64.Imported (caller_region_contains_offset allPerm_true_iff)
open Crypto.BlsFpSqrt.ARM64.Restricted
  (view restrictMem restricted_scope restricted_read8 restricted_read64 restricted_read restricted_write restricted_exec)
open Crypto.BlsFpSqrt.RISCV64.ViewOps (view_mem view_pc view_register)

private theorem scope_view (base : Addr) (sc : BorrowScope) (s : CPU) :
    scope base (view sc s) = scope base s := rfl

private theorem readLimbs_view (sc : BorrowScope) (m : Arm64.Memory) (p : Addr) :
    readLimbs (restrictMem sc m) p = readLimbs m p := by
  simp only [readLimbs, restricted_read64]

private theorem clip_placement {sc : BorrowScope} {m : Arm64.Memory} {p : Addr} {bytes : List (Array UInt8)}
    (placed : ChunkCodePlacement bytes p m)
    (held : ∀ i < byteLength bytes + 2, sc.protected (p + BitVec.ofNat 64 i)) :
    ChunkCodePlacement bytes p (restrictMem sc m) := by
  exact ⟨placed.window, (restricted_exec held).trans placed.executable, placed.packed⟩

private theorem clip_read {sc : BorrowScope} {m : Arm64.Memory} {p : Addr}
    (held : sc.protected p) (grant : m.canRead p 1 = true) : (restrictMem sc m).canRead p 1 = true := by
  have each : ∀ i < 1, sc.protected (p + BitVec.ofNat 64 i) := by
    intro i hi
    have : i = 0 := by omega
    subst i
    simpa using held
  exact (restricted_read each).trans grant

private theorem clip_write {sc : BorrowScope} {m : Arm64.Memory} {p : Addr}
    (held : sc.exclusive p) (grant : m.canWrite p 1 = true) : (restrictMem sc m).canWrite p 1 = true := by
  have each : ∀ i < 1, sc.exclusive (p + BitVec.ofNat 64 i) := by
    intro i hi
    have : i = 0 := by omega
    subst i
    simpa using held
  exact (restricted_write each).trans grant


private theorem inputValue_view (sc : BorrowScope) (s : CPU) :
    inputValue (view sc s) = inputValue s := by
  simp only [inputValue, inputArea, view_register, view_mem, readLimbs_view]

private noncomputable def clip {base : Addr} (c : Invocation base) : Invocation base := by
  let sc := scope base c.cpu
  refine {
    cpu := view sc c.cpu
    pc := c.pc
    codeAligned := c.codeAligned
    inverseCode := ?_
    inversePlacement := ?_
    powerCode := ?_
    powerPlacement := ?_
    productCode := ?_
    productPlacement := ?_
    returnAligned := c.returnAligned
    stackAligned := c.stackAligned
    stackAvailable := c.stackAvailable
    stackRAM := c.stackRAM
    input := c.input
    output := c.output
    literal := c.literal
    pool := c.pool
    one := c.one
    disjoint := c.disjoint
    stackInput := c.stackInput
    stackOutput := c.stackOutput
    separated := c.separated
    inputRead := ?_
    stackRead := ?_
    stackWrite := ?_
    outputWrite := ?_
    exponentRead := ?_
    oneRead := ?_
    poolRead := ?_
    exponentMatch := ?_
    oneMatch := ?_
    poolMatch := ?_
    inverseMatch := ?_
    inputReduced := ?_ }
  · intro j h
    simpa only [view_mem, restricted_read8] using c.inverseCode j h
  · exact clip_placement c.inversePlacement (fun j fits =>
      .inl (.inl (caller_region_contains_offset (inverseArea base) c.inversePlacement.window.noWrap j fits)))
  · intro j h
    simpa only [view_mem, restricted_read8] using c.powerCode j h
  · exact clip_placement c.powerPlacement (fun j fits =>
      .inl (.inr (.inl (caller_region_contains_offset (powerArea base) c.powerPlacement.window.noWrap j fits))))
  · intro j h
    simpa only [view_mem, restricted_read8] using c.productCode j h
  · exact clip_placement c.productPlacement (fun j fits =>
      .inl (.inr (.inr (.inl (caller_region_contains_offset (productArea base) c.productPlacement.window.noWrap j fits)))))
  · exact fun p h => clip_read (.inl (.inr (.inr (.inr (.inr (.inr (.inr h))))))) (c.inputRead p h)
  · exact fun p h => clip_read (.inr (.inr h)) (c.stackRead p h)
  · exact fun p h => clip_write (.inr h) (c.stackWrite p h)
  · exact fun p h => clip_write (.inl h) (c.outputWrite p h)
  · exact fun p h => clip_read (.inl (.inr (.inr (.inr (.inr (.inr (.inl h))))))) (c.exponentRead p h)
  · exact fun p h => clip_read (.inl (.inr (.inr (.inr (.inr (.inl h)))))) (c.oneRead p h)
  · exact fun p h => clip_read (.inl (.inr (.inr (.inr (.inl h))))) (c.poolRead p h)
  · simpa only [view_mem, readLimbs_view] using c.exponentMatch
  · simpa only [view_mem, readLimbs_view] using c.oneMatch
  · simpa only [view_mem, readLimbs_view] using c.poolMatch
  · simpa only [view_mem, restricted_read64] using c.inverseMatch
  · exact (inputValue_view sc c.cpu).symm ▸ c.inputReduced

private theorem widen_loaded (scope : BorrowScope) {m : Arm64.Memory} {p : Addr} {bytes : List (Array UInt8)}
    (code : Crypto.Keccak256.CodeLoaded (fun a => UInt8.ofBitVec ((restrictMem scope m).read8 a)) p bytes) :
    Crypto.Keccak256.CodeLoaded (fun a => UInt8.ofBitVec (m.read8 a)) p bytes := by
  intro i hi
  simpa only [restricted_read8] using code i hi

private theorem widen_placement (scope : BorrowScope) {m : Arm64.Memory} {p : Addr} {bytes : List (Array UInt8)}
    (given : ChunkCodePlacement bytes p (restrictMem scope m)) :
    ChunkCodePlacement bytes p m := by
  refine ⟨given.window, ?_, given.packed⟩
  have held (i : Nat) (hi : i < byteLength bytes + 2) : scope.protected (p + BitVec.ofNat 64 i) :=
    (restricted_scope scope m).exec _ ((allPerm_true_iff _ _ _ _).mp given.executable i hi)
  simpa only [restricted_exec held] using given.executable

private theorem held_power {base : Addr} (c : Invocation base) :
    Crypto.BlsFpPow.RISCV64.Standard.CodeHeld (powAt base) (scope base c.cpu).protected := by
  constructor
  · intro i fit
    exact .inl (.inr (.inl (caller_region_contains_offset (powerArea base)
      c.powerPlacement.window.noWrap i fit)))
  · intro i fit
    exact .inl (.inr (.inr (.inl (caller_region_contains_offset (productArea base)
      c.productPlacement.window.noWrap i fit))))

private theorem link_borrowed {base : Addr} (c : Invocation base)
    (g : List Access) (inCall : g ∈ callEvents base) (a : Access) (member : a ∈ g) :
    CallAccess (scope base c.cpu) (memoryEvent a) := by
  obtain rfl := List.mem_singleton.mp inCall
  obtain rfl := List.mem_singleton.mp member
  refine ⟨?_, by simp [memoryEvent], by simp [memoryEvent], by simp [memoryEvent]⟩
  intro p used
  change ∃ i < 4, p = (base + 46#64) + BitVec.ofNat 64 i at used
  obtain ⟨i, fits, rfl⟩ := used
  rw [BitVec.add_assoc, ← show BitVec.ofNat 64 46 = 46#64 from rfl, ← BitVec.ofNat_add]
  have bound : 46 + i < (inverseArea base).bytes := by
    change 46 + i < 84
    omega
  exact .inl (.inl (caller_region_contains_offset (inverseArea base)
    c.inversePlacement.window.noWrap (46 + i) bound))


private theorem segment_widen {sc : BorrowScope} {s ss endSmall endFull : CPU}
    {image : List (Array UInt8)} {ops : List Crypto.Poly1305.RISCV64.Op} {events : List (List Access)}
    (start : ss = view sc s)
    (access : SegmentAccess image ops ss endSmall)
    (small : Replay image ss.pc ss ops events endSmall)
    (full : Replay image s.pc s ops events endFull) :
    loaded image s.pc s ∧ ChunkCodePlacement image s.pc s.mem ∧
      (∀ j < byteLength image + 2, sc.protected (s.pc + BitVec.ofNat 64 j)) ∧
      (∀ e ∈ events, ∀ a ∈ e, a.isData = true → RAMWindow a.span.1 a.span.2) := by
  have code := access.imageBytes
  have placed := access.placement
  rw [start, view_pc] at code
  rw [start, view_pc, view_mem] at placed
  refine ⟨widen_loaded sc code, widen_placement sc placed, ?_, access.dataRAM events small⟩
  intro j fits
  exact (restricted_scope sc s.mem).exec _ ((allPerm_true_iff _ _ _ _).mp placed.executable j fits)

structure FullPath {base : Addr} (c : Invocation base) (events : List (List Access)) (out : CPU) : Prop where
  linked : ∃ front middle back before after,
    events = front ++ (callEvents base ++ (middle ++ back)) ∧
    Replay preludeImage c.cpu.pc c.cpu entry front before ∧
    Crypto.BlsFpPow.RISCV64.Standard.Native (powAt base) (linkStep before) middle after ∧
    Replay tailImage after.pc after finish back out
  frame : ∀ p, ¬(scope base c.cpu).exclusive p → out.mem.cells p = c.cpu.mem.cells p

def Scheduled {base : Addr} (c : Invocation base) (env : c.Environment)
    (events : List (List Access)) (out : CPU) : Prop :=
  SailExecution env events out ∧ ∃ serial, FullPath c events serial

set_option maxHeartbeats 2000000 in
private theorem project_result {base : Addr} (c : Invocation base) {small serial out : CPU}
    (serialResult : SerialResult (clip c) small)
    (sameEnd : small = view (scope base c.cpu) serial)
    (outAgrees : BorrowAgreement (scope base c.cpu).protected serial out)
    (frame : ∀ p, ¬(scope base c.cpu).exclusive p → serial.mem.cells p = c.cpu.mem.cells p)
    (platform : ∀ r : Reg, r = 3#5 ∨ r = 4#5 → small.reg r = c.cpu.reg r) : Result c out := by
  have reads : ReadSame out.mem serial.mem (outputArea c.cpu) :=
    fun p here => (outAgrees.memory p (.inr (.inl here))).symm
  have limbs := reads.limbs c.output.extent (by change 48 ≤ 48; decide)
  have reg (r : Reg) : out.reg r = small.reg r := by
    rw [sameEnd, view_register]
    simp only [CPU.reg, outAgrees.registers]
  have pc : out.pc = small.pc := by rw [sameEnd, view_pc]; exact outAgrees.pc.symm
  refine ⟨?_, (reg _).trans serialResult.code, pc.trans serialResult.pc, (reg _).trans serialResult.stack,
    fun i => (reg _).trans (serialResult.saved i), fun r h => (reg _).trans (platform r h),
    fun p held offStack offOutput => (outAgrees.memory p held).symm.trans (frame p (fun h => h.elim offOutput offStack))⟩
  have value := serialResult.value
  rw [sameEnd, view_mem, readLimbs_view] at value
  unfold resultBytes inputBytes reference
  rw [limbs]
  change (readLimbs serial.mem (outputArea c.cpu).base).value =
    inverseValue (view (scope base c.cpu) c.cpu) at value
  rw [value]
  unfold inverseValue
  rw [inputValue_view, ofLE_toLE]
  have bound := (readLimbs c.cpu.mem (inputArea c.cpu).base).value_lt
  rw [show Crypto.X25519.Add.B ^ 6 = 256 ^ 48 by decide] at bound
  change inputValue c.cpu < 256 ^ 48 at bound
  rw [Nat.mod_eq_of_lt bound]

private theorem restore_entry {base : Addr} (c : Invocation base) {front : List (List Access)}
    (prologue : Replay preludeImage (clip c).cpu.pc (clip c).cpu entry front (entered (clip c).cpu)) :
    Replay preludeImage c.cpu.pc c.cpu entry front (entered c.cpu) ∧
      entered (clip c).cpu = view (scope base c.cpu) (entered c.cpu) ∧
      ∀ p, ¬(scope base c.cpu).exclusive p → (entered c.cpu).mem.cells p = c.cpu.mem.cells p := by
  have init : (clip c).cpu = view (scope base c.cpu) c.cpu := rfl
  obtain ⟨before, fullEntry, sameEntry, frameEntry⟩ := restore_poly prologue c.cpu init
  have reached := fullEntry.execution
  change before = entered c.cpu at reached
  subst before
  exact ⟨fullEntry, sameEntry, frameEntry⟩

private theorem link_projection {base : Addr} (c : Invocation base)
    (entryView : entered (clip c).cpu = view (scope base c.cpu) (entered c.cpu)) :
    powerEntry (clip c).cpu = view (scope base c.cpu) (powerEntry c.cpu) := by
  have pc : c.cpu.pc.toNat % 2 = 0 := c.pc.symm ▸ c.codeAligned
  have pcSmall : (clip c).cpu.pc.toNat % 2 = 0 := pc
  rw [← link_effect (clip c).cpu pcSmall, ← link_effect c.cpu pc, entryView]
  rfl

private def CodeWindow (P : Addr → Prop) (bytes : List (Array UInt8)) (cpu : CPU) : Prop :=
  loaded bytes cpu.pc cpu ∧ ChunkCodePlacement bytes cpu.pc cpu.mem ∧
    ∀ j < byteLength bytes + 2, P (cpu.pc + BitVec.ofNat 64 j)

private theorem schedule_call {base : Addr} (c : Invocation base) (env : c.Environment)
    {after serial : CPU} {front middle back : List (List Access)}
    (rawEntry : Replay preludeImage c.cpu.pc c.cpu entry front (entered c.cpu))
    (rawPower : Crypto.BlsFpPow.RISCV64.Standard.Native (powAt base) (powerEntry c.cpu) middle after)
    (rawTail : Replay tailImage after.pc after finish back serial)
    (entryWindow : CodeWindow (scope base c.cpu).protected preludeImage c.cpu)
    (tailWindow : CodeWindow (scope base c.cpu).protected tailImage after)
    (prefixRights : ∀ e ∈ front, ∀ a ∈ e, CallAccess (scope base c.cpu) (memoryEvent a))
    (midRights : ∀ e ∈ middle, ∀ a ∈ e, CallAccess (scope base c.cpu) (memoryEvent a))
    (endRights : ∀ e ∈ back, ∀ a ∈ e, CallAccess (scope base c.cpu) (memoryEvent a))
    (entryRam : ∀ e ∈ front, ∀ a ∈ e, a.isData = true → RAMWindow a.span.1 a.span.2)
    (tailRam : ∀ e ∈ back, ∀ a ∈ e, a.isData = true → RAMWindow a.span.1 a.span.2) :
    ∃ out, SailExecution env (front ++ (callEvents base ++ (middle ++ back))) out ∧
      BorrowAgreement (scope base c.cpu).protected serial out := by
  obtain ⟨mEntry, afterEntry, first, entryView, entryStable, entryAgrees⟩ :=
    schedule_owned_segment (env := env.schedule) rawEntry entryWindow.1 entryWindow.2.1
      entryWindow.2.2 prefixRights entryRam 0
      (BorrowAgreement.refl _ _) prelude_valid prelude_decode env.board env.initial
  obtain ⟨mPower, enteredChild, link, enteredEq, childView, linkStable, childAgrees⟩ :=
    schedule_link c (env := env.schedule) front.length entryAgrees (env.board.of_system entryStable) entryView
  obtain ⟨afterChild, middleSchedule, middleAgrees⟩ :=
    rawPower.schedule env.schedule (held_power c) midRights (front.length + 1) enteredChild childAgrees
  obtain ⟨mReturn, childRun, afterView, powerStable⟩ :=
    middleSchedule.to_sail ⟨held_power c, env.ram⟩ midRights
      (env.board.of_system (entryStable.trans linkStable)) childView
  obtain ⟨final, out, last, outView, tailStable, outAgrees⟩ :=
    schedule_owned_segment (env := env.schedule) rawTail tailWindow.1 tailWindow.2.1
      tailWindow.2.2 endRights tailRam (front.length + 1 + middle.length)
      middleAgrees tail_valid tail_decode
      (env.board.of_system ((entryStable.trans linkStable).trans powerStable)) afterView
  exact ⟨out, ⟨front, middle, back, mEntry, mPower, mReturn, final, afterEntry, enteredChild,
      afterChild, rfl, first, link, enteredEq, childRun, last, outView,
      ((entryStable.trans linkStable).trans powerStable).trans tailStable⟩, outAgrees⟩

set_option maxHeartbeats 8000000 in
private theorem realize_call {base : Addr} (c : Invocation base) (env : c.Environment)
    {s : CPU} {front middle back : List (List Access)}
    (prologue : Replay preludeImage (clip c).cpu.pc (clip c).cpu entry front (entered (clip c).cpu))
    (power : Crypto.BlsFpPow.RISCV64.Standard.Native (powAt base) (powerEntry (clip c).cpu) middle s)
    (powered : Powered (clip c) s) (tail : Replay tailImage s.pc s finish back (finished s))
    (platform : ∀ r : Reg, r = 3#5 ∨ r = 4#5 → (finished s).reg r = c.cpu.reg r) :
    ∃ out, Scheduled c env (front ++ (callEvents base ++ (middle ++ back))) out ∧ Result c out ∧
      ∀ e ∈ front ++ (callEvents base ++ (middle ++ back)),
        ∀ a ∈ e.map memoryEvent, CallAccess (scope base c.cpu) a := by
  let sc := scope base c.cpu
  let small := clip c
  have init : small.cpu = view sc c.cpu := rfl
  have smallPerm : ScopedPermissions sc small.cpu.mem := restricted_scope sc c.cpu.mem
  have prefixRights := prologue.borrowed_accesses smallPerm
  have midRights := power.borrowed (smallPerm.preserved (prelude_permissions small.cpu))
  have endRights := tail.borrowed_accesses (smallPerm.preserved powered.permission)
  obtain ⟨rawEntry, sameEntry, frameEntry⟩ := restore_entry c prologue
  have frontBytes := segment_widen init (prelude_access small) prologue rawEntry
  obtain ⟨after, rawPower, samePower, framePower⟩ := restore_power power (powerEntry c.cpu) (link_projection c sameEntry)
  obtain ⟨serial, rawTail, sameEnd, frameTail⟩ := restore_poly tail after samePower
  have tailPC : s.pc = after.pc := by
    have pcEq := congrArg CPU.pc samePower
    exact pcEq
  rw [tailPC] at rawTail
  have backBytes := segment_widen samePower (tail_access powered) tail rawTail
  obtain ⟨out, exec, outAgrees⟩ :=
    schedule_call c env rawEntry rawPower rawTail
      ⟨frontBytes.1, frontBytes.2.1, frontBytes.2.2.1⟩ ⟨backBytes.1, backBytes.2.1, backBytes.2.2.1⟩
      prefixRights midRights endRights frontBytes.2.2.2 backBytes.2.2.2
  have frame : ∀ p, ¬sc.exclusive p → serial.mem.cells p = c.cpu.mem.cells p := by
    intro p away
    have eq := congrArg (fun st : CPU => st.mem.cells p) (link_effect c.cpu (c.pc.symm ▸ c.codeAligned))
    exact (frameTail p away).trans ((framePower p away).trans (eq.symm.trans (frameEntry p away)))
  have nativePath : FullPath c (front ++ (callEvents base ++ (middle ++ back))) serial :=
    ⟨⟨front, middle, back, entered c.cpu, after, rfl, rawEntry,
      (link_effect c.cpu (c.pc.symm ▸ c.codeAligned)).symm ▸ rawPower, rawTail⟩, frame⟩
  refine ⟨out, ⟨exec, serial, nativePath⟩,
    project_result c (serial_result powered) sameEnd outAgrees frame platform, ?_⟩
  intro e observed a member
  obtain ⟨access, inside, rfl⟩ := List.mem_map.mp member
  simp only [List.mem_append] at observed
  rcases observed with h | h | h | h
  · exact prefixRights e h access inside
  · exact link_borrowed c e h access inside
  · exact midRights e h access inside
  · exact endRights e h access inside

private theorem realize {base : Addr} (c : Invocation base) (env : c.Environment)
    {events : List (List Access)} {smallOut : CPU} (native : Native (clip c) events smallOut) :
    ∃ out, Scheduled c env events out ∧ Result c out ∧
      ∀ e ∈ events, ∀ a ∈ e.map memoryEvent, CallAccess (scope base c.cpu) a := by
  have platform := native.platform
  cases native with
  | call prologue power powered tail =>
    exact realize_call c env prologue power powered tail platform

def specification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => List Access → Nat
  scope := fun {base} c => scope base c.cpu
  accesses := List.map memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env tick s := env.permitted tick s
  result := Result
  stepBound := fun _ => instructionBound
  scheduled := Scheduled
  costed := fun c env profile events out cost => Scheduled c env events out ∧ cost = (events.map profile).sum
  samePublic := SamePublic

namespace bls_fp_inverse

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun proof => proof.1)
  · intro base c env
    obtain ⟨_, _, events, count, path, _⟩ := Standard.paired (c := clip c) (d := clip c) ⟨rfl, rfl, rfl, rfl⟩
    obtain ⟨out, run, value, grants⟩ := realize c env path
    exact ⟨out, events, run, count, value, grants⟩
  · intro base c d envS envT known profile
    obtain ⟨_, _, events, _, pathS, pathT⟩ := Standard.paired (c := clip c) (d := clip d)
      ⟨known.stack, known.input, known.output, known.link⟩
    obtain ⟨outS, runS, _, _⟩ := realize c envS pathS
    obtain ⟨outT, runT, _, _⟩ := realize d envT pathT
    exact ⟨outS, outT, events, _, ⟨runS, rfl⟩, ⟨runT, rfl⟩⟩

#print axioms equal
end bls_fp_inverse
end Crypto.BlsFpInverse.RISCV64.Standard.Ambient
