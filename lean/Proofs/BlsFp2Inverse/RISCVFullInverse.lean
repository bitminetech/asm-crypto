import Proofs.BlsFp2Inverse.RISCVClipped
import Proofs.BlsFpInverse.RISCVStandardAmbient

namespace Crypto.BlsFpInverse.RISCV64.Standard

open Crypto.Baseline Crypto.RISCV64.SailPort
open Crypto.BlsFpSqrt.RISCV64.Standard (restore_poly restore_power)
open Crypto.Poly1305.RISCV64 (Replay)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.SHA512Block.RISCV64 (SegmentAccess)
open Crypto.RISCV64 (Addr CPU Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (allPerm_true_iff)
open Crypto.BlsFpSqrt.ARM64.Restricted
  (view restrictMem restricted_scope restricted_read8 restricted_read64 restricted_read restricted_write restricted_exec)
open Crypto.BlsFpSqrt.RISCV64.ViewOps (view_mem view_pc view_register)
open Crypto.BlsFpMul.RISCV64 (readLimbs)

theorem widen_placement {sc : BorrowScope} {m : Arm64.Memory} {p : Addr} {bytes : List (Array UInt8)}
    (given : ChunkCodePlacement bytes p (restrictMem sc m)) :
    ChunkCodePlacement bytes p m := by
  refine ⟨given.window, ?_, given.packed⟩
  have held (i : Nat) (hi : i < byteLength bytes + 2) : sc.protected (p + BitVec.ofNat 64 i) :=
    (restricted_scope sc m).exec _ ((allPerm_true_iff _ _ _ _).mp given.executable i hi)
  simpa only [restricted_exec held] using given.executable

private theorem widen_read {sc : BorrowScope} {m : Arm64.Memory} {p : Addr}
    (grant : (restrictMem sc m).canRead p 1 = true) : m.canRead p 1 = true := by
  have canRead := ((Bool.and_eq_true _ _).mp grant).1
  have access := (allPerm_true_iff _ _ _ _).mp canRead 0 (by decide)
  have held : sc.protected p := (restricted_scope sc m).read p (by simpa using access)
  have inside : ∀ i < 1, sc.protected (p + BitVec.ofNat 64 i) := by
    intro i h
    have zero : i = 0 := by omega
    simpa [zero] using held
  rw [restricted_read inside] at grant
  exact grant

private theorem widen_write {sc : BorrowScope} {m : Arm64.Memory} {p : Addr}
    (grant : (restrictMem sc m).canWrite p 1 = true) : m.canWrite p 1 = true := by
  have access := (allPerm_true_iff _ _ _ _).mp grant 0 (by decide)
  have owns := (restricted_scope sc m).write p (by simpa using access)
  have inside : ∀ i < 1, sc.exclusive (p + BitVec.ofNat 64 i) := by
    intro i h
    have zero : i = 0 := by omega
    simpa [zero] using owns
  rw [restricted_write inside] at grant
  exact grant

private def widen {base : Addr} {sc : BorrowScope} (c : Invocation base)
    (actual : CPU) (entryEq : c.cpu = view sc actual) : Invocation base := by
  have entryPC : c.cpu.pc = actual.pc := by rw [entryEq]; rfl
  have reg (r : Crypto.RISCV64.Reg) : c.cpu.reg r = actual.reg r := by rw [entryEq]; rfl
  have memory : c.cpu.mem = restrictMem sc actual.mem := by rw [entryEq]; rfl
  have left : inputArea c.cpu = inputArea actual := by unfold inputArea; rw [reg]
  have right : outputArea c.cpu = outputArea actual := by unfold outputArea; rw [reg]
  have stack : frame c.cpu = frame actual := by unfold frame; rw [reg]
  refine { c with
    cpu := actual
    pc := entryPC.symm.trans c.pc
    inverseCode := fun j fit => by simpa only [memory, restricted_read8] using c.inverseCode j fit
    inversePlacement := widen_placement (memory ▸ c.inversePlacement)
    powerCode := fun j fit => by simpa only [memory, restricted_read8] using c.powerCode j fit
    powerPlacement := widen_placement (memory ▸ c.powerPlacement)
    productCode := fun j fit => by simpa only [memory, restricted_read8] using c.productCode j fit
    productPlacement := widen_placement (memory ▸ c.productPlacement)
    input := left ▸ c.input
    output := right ▸ c.output
    stackRAM := by rw [← stack]; exact c.stackRAM
    returnAligned := by rw [← reg]; exact c.returnAligned
    stackAligned := by rw [← reg]; exact c.stackAligned
    stackAvailable := by rw [← reg]; exact c.stackAvailable
    disjoint := left ▸ right ▸ c.disjoint
    stackInput := left ▸ stack ▸ c.stackInput
    stackOutput := right ▸ stack ▸ c.stackOutput
    separated := by
      have equal : scope base c.cpu = scope base actual := by rw [entryEq]; rfl
      simpa only [equal] using c.separated
    inputRead := fun p h => widen_read (memory ▸ c.inputRead p (left.symm ▸ h))
    stackRead := fun p h => widen_read (memory ▸ c.stackRead p (stack.symm ▸ h))
    stackWrite := fun p h => widen_write (memory ▸ c.stackWrite p (stack.symm ▸ h))
    outputWrite := fun p h => widen_write (memory ▸ c.outputWrite p (right.symm ▸ h))
    exponentRead := fun p h => widen_read (memory ▸ c.exponentRead p h)
    oneRead := fun p h => widen_read (memory ▸ c.oneRead p h)
    poolRead := fun p h => widen_read (memory ▸ c.poolRead p h)
    exponentMatch := by simpa only [memory, readLimbs, restricted_read64] using c.exponentMatch
    oneMatch := by simpa only [memory, readLimbs, restricted_read64] using c.oneMatch
    poolMatch := by simpa only [memory, readLimbs, restricted_read64] using c.poolMatch
    inverseMatch := by simpa only [memory, restricted_read64] using c.inverseMatch
    inputReduced := by simpa only [inputValue, left, memory, readLimbs, restricted_read64] using c.inputReduced }

structure EnclosingFull {base : Addr} (s : CPU) (trace : List (List Access)) (out : CPU) : Prop where
  replay : ∃ front mid back entered after,
    trace = front ++ (callEvents base ++ (mid ++ back)) ∧
    Replay preludeImage s.pc s entry front entered ∧
    Crypto.BlsFpPow.RISCV64.Standard.Native (powAt base) (linkStep entered) mid after ∧
    Replay tailImage after.pc after finish back out

set_option maxHeartbeats 8000000 in
theorem restore_enclosing {base : Addr} {c : Invocation base} {sc : BorrowScope}
    (included : ∀ p, (scope base c.cpu).protected p → sc.protected p)
    (permissions : ScopedPermissions sc c.cpu.mem)
    {trace : List (List Access)} {serial initial : CPU} (native : Native c trace serial)
    (initialView : c.cpu = view sc initial)
    {env : MemorySchedule sc.protected} (tick : Nat) {current : CPU}
    (agree : BorrowAgreement sc.protected initial current)
    (ram : ∀ p, sc.protected p → RAMWindow p 1)
    {machine : Machine} (board : ScalarBoard machine) (state : StateAgrees machine current) :
    ∃ full final out, EnclosingFull (base := base) initial trace full ∧ serial = view sc full ∧
      (∀ p, ¬sc.exclusive p → full.mem.cells p = initial.mem.cells p) ∧
      EnclosingSail env base tick machine current trace final out ∧ StateAgrees final out ∧
      SystemRegistersAgree machine final ∧ BorrowAgreement sc.protected full out := by
  let wide := widen c initial initialView
  have wideCPU : wide.cpu = initial := rfl
  have wideScope : scope base wide.cpu = scope base c.cpu := by rw [wideCPU, initialView]; rfl
  have fullInclude (p : Addr) (h : (scope base wide.cpu).protected p) : sc.protected p :=
    included p (wideScope ▸ h)
  cases native with
  | @call u front middle back prologue power powered tail =>
    obtain ⟨before, frontFull, frontView, frontFrame⟩ := restore_poly prologue initial initialView
    have reached := frontFull.execution
    change before = entered initial at reached
    subst before
    have pc : initial.pc.toNat % 2 = 0 := wide.pc.symm ▸ wide.codeAligned
    have smallPC : c.cpu.pc.toNat % 2 = 0 := c.pc.symm ▸ c.codeAligned
    have viewLink : powerEntry c.cpu = view sc (powerEntry initial) := by
      rw [← link_effect c.cpu smallPC, ← link_effect initial pc, frontView]
      rfl
    obtain ⟨after, workFull, workView, workFrame⟩ := restore_power power (powerEntry initial) viewLink
    obtain ⟨full, tailFull, tailView, tailFrame⟩ := restore_poly tail after workView
    have pcFront : c.cpu.pc = initial.pc := by rw [initialView]; rfl
    have pcTail : u.pc = after.pc := by rw [workView]; rfl
    rw [pcFront] at frontFull
    rw [pcTail] at tailFull
    have midRights := power.borrowed (permissions.preserved (prelude_permissions c.cpu))
    have tailRights := tail.borrowed_accesses (permissions.preserved powered.permission)
    have prefixRights := prologue.borrowed_accesses permissions
    have frontAccess := prelude_access c
    have backAccess := tail_access powered
    have fullFrontCode := fun j h => by
      have source := frontAccess.imageBytes j h
      simpa only [initialView, view_pc, view_mem, restricted_read8] using source
    have fullTailCode := fun j h => by
      have source := backAccess.imageBytes j h
      simpa only [workView, view_pc, view_mem, restricted_read8] using source
    have frontPlace : ChunkCodePlacement preludeImage initial.pc initial.mem :=
      widen_placement (by simpa only [initialView, view_pc, view_mem] using frontAccess.placement)
    have tailPlace : ChunkCodePlacement tailImage after.pc after.mem :=
      widen_placement (by simpa only [workView, view_pc, view_mem] using backAccess.placement)
    obtain ⟨mEntry, afterEntry, first, entryView, entryStable, entryAgrees⟩ :=
      schedule_owned_segment (env := env) frontFull fullFrontCode frontPlace
        (fun j h => restricted_scope sc initial.mem |>.exec _
          ((allPerm_true_iff _ _ _ _).mp
            (by simpa only [initialView, view_pc, view_mem] using frontAccess.placement.executable) j h))
        prefixRights (frontAccess.dataRAM front prologue) tick agree prelude_valid prelude_decode board state
    obtain ⟨mPower, enteredChild, link, enteredEq, childView, linkStable, childAgrees⟩ :=
      schedule_link_enclosing wide fullInclude (env := env) (tick + front.length) entryAgrees
        (board.of_system entryStable) entryView
    have held := held_power_enclosing c included
    obtain ⟨afterChild, middleSchedule, middleAgrees⟩ :=
      workFull.schedule env held midRights (tick + front.length + 1) enteredChild childAgrees
    obtain ⟨mReturn, retired, afterView, powerStable⟩ :=
      middleSchedule.to_sail ⟨held, ram⟩ midRights (board.of_system (entryStable.trans linkStable)) childView
    obtain ⟨final, out, last, outView, tailStable, outAgrees⟩ :=
      schedule_owned_segment (env := env) tailFull fullTailCode tailPlace
        (fun j h => restricted_scope sc after.mem |>.exec _
          ((allPerm_true_iff _ _ _ _).mp
            (by simpa only [workView, view_pc, view_mem] using backAccess.placement.executable) j h))
        tailRights (backAccess.dataRAM back tail) (tick + front.length + 1 + middle.length)
        middleAgrees tail_valid tail_decode (board.of_system ((entryStable.trans linkStable).trans powerStable)) afterView
    refine ⟨full, final, out, ⟨front, middle, back, entered initial, after, rfl, frontFull,
      (link_effect initial pc).symm ▸ workFull, tailFull⟩, tailView, ?_,
      ⟨front, middle, back, mEntry, mPower, mReturn, afterEntry, enteredChild, afterChild,
        rfl, first, link, enteredEq, retired, last⟩, outView,
      ((entryStable.trans linkStable).trans powerStable).trans tailStable, outAgrees⟩
    intro p h
    have constMem := congrArg (fun s : CPU => s.mem.cells p) (link_effect initial pc)
    exact (tailFrame p h).trans ((workFrame p h).trans (constMem.symm.trans (frontFrame p h)))

end Crypto.BlsFpInverse.RISCV64.Standard
