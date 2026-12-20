import Proofs.KzgChallenge.RISCVSchedule
import Proofs.BlsG2Uncompress.RISCVWalk
import Proofs.KzgVerifyBlobKzgProof.RISCVHashCall
import Proofs.KzgChallenge.RISCVView
import Proofs.BlsXmd.RISCVReady

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.Challenge.RISCV64

open Crypto.Baseline Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.BlsFp6Mul.RISCV64 (view)
open Crypto.Poly1305.RISCV64 (Op Replay)
open Crypto.HMACSHA256.RISCV64 (shaInstructionEvents)
open Crypto.BlsHashToG2Point (Retained)
open private scalar_view scalar_frame from Proofs.BlsFp6Mul.RISCVViewReplay
open private permitted_lift from Proofs.KzgChallenge.RISCVView
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_scope restricted_read8 view_mem)
open Crypto.HMACSHA256.RISCV64 (permitted_access_borrow)

open Crypto.BlsG2Uncompress.RISCV64 (Walk TextImage PolyImage)
open Crypto.ARM64.Imported (allPerm_true_iff)
open Crypto.HMACSHA256.RISCV64 (sha_events_flatten)
open private scoped_read scoped_exec from Proofs.BlsFp6Mul.RISCVMemoryView

theorem Code.verified (image : Image) (i : Code) : PolyImage (i.bytes image) := by
  refine ⟨?_,i.packed image⟩
  cases i
  · exact ⟨wrapper_valid image,sail_certificate image⟩
  · exact ⟨Crypto.Kzg.FrFromDigest.RISCV64.wrapper_valid,Crypto.Kzg.FrFromDigest.RISCV64.sail_certificate⟩
  · exact ⟨Crypto.Kzg.FrMul.RISCV64.operand_forms,Crypto.Kzg.FrMul.RISCV64.sail_certificate⟩

theorem placed_walk {image : Image} {base : Addr} {c : FullInvocation image base}
    (place : c.Placement) {small s t : CPU} (same : SharedFrame c small)
    {sc : BorrowScope} (eq : small = view sc s) (i : Code) {ops e}
    (r : Replay (i.bytes image) (i.address image base) s ops e t) : Walk s e t := by
  obtain ⟨bytes,placement⟩ := placed_code place same i
  have text : TextImage (i.bytes image) (i.address image base) small := ⟨bytes,placement.executable⟩
  rw [eq] at text
  exact .poly text.widen (i.verified image) r

structure HashReady (base : Addr) (s : CPU) (code : List Instruction) : Prop where
  returns : ∃ i ∈ code, i.op = .ret
  window : RAMWindow base Crypto.RISCV64.image.size
  aligned : base.toNat % 8 = 0
  executable : s.mem.canExec base (codeEnd + 2) = true
  data : ∀ a ∈ accessTrace code s, a.isData = true → DataPlacement a
  boundary : (s.pc-base).toNat ∈ shaStarts
  read : ∀ j < Crypto.RISCV64.image.size, (s.mem.perm (base + BitVec.ofNat 64 j)).r = true

inductive SerialPath : CPU → List (List Access) → CPU → Prop where
  | block {s t e} (run : Walk s e t) : SerialPath s e t
  | hash {base s t code} (run : ImageExecution base s code t) (ok : PermittedPath base s code)
      (ready : HashReady base s code) : SerialPath s (shaInstructionEvents code s) t
  | append {s t u a b} (left : SerialPath s a t) (right : SerialPath t b u) : SerialPath s (a ++ b) u

theorem SerialPath.access {s t e} (run : SerialPath s e t) : Retained s.mem t.mem := by
  induction run with
  | block h => exact ⟨h.stable.permissions,h.stable.keeps_read⟩
  | hash h _ _ =>
    have r := Crypto.BlsXmd.RISCV64.retained_hash h
    exact ⟨funext r.perm,r.read⟩
  | append _ _ l r => exact l.trans r

theorem restore_sha_events {sc : BorrowScope} {base : Addr} {small output : CPU} {ops : List Instruction}
    (path : ImageExecution base small ops output) (grants : PermittedPath base small ops)
    (actual : CPU) (seen : small = view sc actual) :
    ∃ out, ImageExecution base actual ops out ∧ PermittedPath base actual ops ∧
      output = view sc out ∧ (∀ p, ¬sc.exclusive p → out.mem.cells p = actual.mem.cells p) ∧
      shaInstructionEvents ops small = shaInstructionEvents ops actual := by
  induction path generalizing actual with
  | nil => exact ⟨actual,.nil _,.nil _,seen,fun _ _ => rfl,rfl⟩
  | @cons s out i tail decoded last rest ih =>
    subst s
    cases grants with
    | cons image allowed later =>
      have obs := BorrowAgreement.observations (P := fun _ => False) (s := view sc actual)
        (t := actual) ⟨rfl,rfl,fun _ h => h.elim⟩ i
      rw [obs,view_mem] at allowed
      have access := List.all_eq_true.mp allowed
      have owned := fun a hit => permitted_access_borrow (restricted_scope sc actual.mem) a (access a hit)
      obtain ⟨endCPU,serial,perms,placed,off,trace⟩ := ih later (i.step actual) (scalar_view sc i actual)
      have loaded : ImageLoaded base actual.mem := by
        intro j hj
        exact (restricted_read8 sc actual.mem _).symm.trans (image j hj)
      have permit := List.all_eq_true.mpr (fun a hit => permitted_lift sc actual.mem a (access a hit))
      refine ⟨endCPU,.cons decoded last serial,.cons loaded permit perms,placed,
        fun p h => (off p h).trans (scalar_frame sc actual i owned p h),?_⟩
      rw [shaInstructionEvents,shaInstructionEvents,obs,trace]

theorem HashPath.sha_lift {image : Image} {base : Addr} {c : Invocation image base}
    {w entry out : CPU} {ops : List Crypto.Poly1305.RISCV64.Op} {events sha : List (List Access)}
    (h : HashPath c w ops events sha entry out)
    (place : CallerPlacement (hashTarget image base) entry 131200) {sc : BorrowScope} (serial : CPU)
    (seen : entry = view sc serial) :
    ∃ u, SerialPath serial sha u ∧ out = view sc u ∧
      ∀ p, ¬sc.exclusive p → u.mem.cells p = serial.mem.cells p := by
  obtain ⟨small, path, perms, _, _⟩ := sha_call_path h.shaEntry
  have exit := path.to_first_return perms (call_has_return (message c.blob c.commitment).bytes.size)
  rw [call_instruction_count] at exit
  have e : runUntilReturn (hashTarget image base) entry (callSteps (message c.blob c.commitment).bytes.size) = some small := exit
  rw [h.shaReturned] at e
  obtain rfl := Option.some.inj e
  obtain ⟨u,ran,ok,eq,off,trace⟩ := restore_sha_events path perms serial seen
  rw [h.shaShape,trace]
  refine ⟨u,.hash ran ok ⟨call_has_return _,place.imageWindow,h.shaEntry.imageAligned,?_,?_,?_,?_⟩,eq,off⟩
  · have exec := place.fetchExecutable
    rw [seen,view_mem] at exec
    apply (allPerm_true_iff _ _ _ _).mpr
    intro j hj
    have r := (allPerm_true_iff _ (·.x) _ _).mp exec j hj
    change ((restrictMem sc serial.mem).perm _).x = true at r
    rw [scoped_exec] at r
    simp only [Bool.and_eq_true] at r
    exact r.1
  · rw [← sha_events_flatten,← trace,sha_events_flatten]
    exact place.access_trace h.shaEntry
  · have start : (entry.pc - hashTarget image base).toNat ∈ shaStarts := by
      simpa [h.shaEntry.pc] using sha_entry_boundary
    rw [seen] at start
    exact start
  · intro j hj
    have read := h.shaEntry.imageRead
    rw [seen,view_mem] at read
    simp only [Arm64.Memory.canRead,Bool.and_eq_true] at read
    have r := (allPerm_true_iff _ (·.r) _ _).mp read.1 j hj
    change ((restrictMem sc serial.mem).perm _).r = true at r
    rw [scoped_read] at r
    simp only [Bool.and_eq_true] at r
    exact r.1

theorem BlobRun.lift {image : Image} {base : Addr} {c : FullInvocation image base}
    {out : CPU} {events : List (List Access)} (run : BlobRun c out events) (place : c.Placement)
    (s : CPU) (seen : c.cpu = view (scope image base c.cpu) s) :
    ∃ t, SerialPath s events t ∧ out = view (scope image base c.cpu) t ∧
      ∀ p, ¬(scope image base c.cpu).exclusive p → t.mem.cells p = s.mem.cells p := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,h,_,d,f,rfl⟩ := run.path
  obtain ⟨x,a,ax,oa⟩ := restore_replay h.wrapper s seen
  obtain ⟨y,b,by',ob⟩ := h.sha_lift (sha_placement h place).1 x ax
  obtain ⟨z,g,gz,og⟩ := restore_replay d.edgePath y by'
  obtain ⟨j,i,ij,oi⟩ := restore_replay d.digest.wrapper z gz
  obtain ⟨k,l,lk,ol⟩ := restore_replay d.digest.multiply j ij
  obtain ⟨m,n,nm,on'⟩ := restore_replay d.digest.returnPath k lk
  obtain ⟨t,r,rt,orr⟩ := restore_replay f.path m nm
  have frame := SharedFrame.after_sha h
  have mid := frame.replay d.edgePath
  have before := mid.replay d.digest.wrapper
  have after := before.replay d.digest.multiply
  have finish := after.replay d.digest.returnPath
  have ab := (SerialPath.block (placed_walk place (.initial c) seen .wrapper a)).append b
  have abc := ab.append (.block (placed_walk place frame by' .wrapper g))
  have first := abc.append (.block (placed_walk place mid gz .digest i))
  have second := first.append (.block (placed_walk place before ij .multiply l))
  have last := second.append (.block (placed_walk place after lk .digest n))
  have all := last.append (.block (placed_walk place finish nm .wrapper r))
  refine ⟨t,all,rt,?_⟩
  intro p h
  rw [orr p h,on' p h,ol p h,oi p h,og p h,ob p h,oa p h]

#print axioms Code.verified
#print axioms placed_walk
#print axioms SerialPath.access
#print axioms restore_sha_events
#print axioms HashPath.sha_lift
#print axioms BlobRun.lift

end Crypto.Kzg.Challenge.RISCV64
