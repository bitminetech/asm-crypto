import Proofs.KzgVerifyBlobKzgProofBatch.ARMPointArgs


set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 40000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PointArgs
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Arm64 Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine checkStraightLine_permitted fragment_replay routineImage)
open Calls (program)

private theorem flatten (xs : List (Array UInt8)) (acc : Array UInt8) :
    (xs.foldl (· ++ ·) acc).toList.map UInt8.toBitVec =
    acc.toList.map UInt8.toBitVec ++ xs.flatMap (fun chunk => chunk.toList.map UInt8.toBitVec) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih => rw [List.foldl_cons, ih]; simp

theorem placed_image (p : Placement) :
    program p = routineImage (arm64Instructions.set arm64ShaIndex p.2.2) := by
  funext base
  unfold Calls.program routineImage Crypto.HMACSHA256.ARM64.programAt
  dsimp only
  rw [flatten]
  rfl

theorem sequence {p : Placement} {base : BitVec 64} {instructions : List Instr} {start : Nat}
    {s : State} (ok : checkStraightLine (program p) start instructions = true)
    (pc : s.pc = base + BitVec.ofNat 64 start)
    (loaded : (program p base).CodeLoaded s.mem)
    (live : (runDecoded instructions s).status = .Running) :
    LinkedExecution (fun _ : Unit => program p base) s (decodedEvents instructions s)
      (runDecoded instructions s) := by
  rw [placed_image] at ok loaded ⊢
  obtain ⟨log,path⟩ := fragment_replay ok pc loaded live
  have events : ∀ {image : Arm64.Program} {t u : State} {xs : List Instr} {ev : List InstructionObservation},
      Crypto.Poly1305.ARM64.Replay image t xs ev u → ev = decodedEvents xs t := by
    intro image t u xs ev run
    induction run with
    | nil => rfl
    | step _ _ _ _ ih => rw [decodedEvents, ih]; rfl
  rw [← events path]
  exact replay_linked (routine := ()) path (checkStraightLine_permitted ok)

def launch (proof : Bool) (p : Placement) (base : BitVec 64) (s : State) :=
  Calls.entered p (call proof) base (runDecoded (ops proof) s)

def log (proof : Bool) (p : Placement) (base : BitVec 64) (s : State) :=
  decodedEvents (ops proof) s ++ Calls.callLog p (call proof) base s.sp

theorem run (proof : Bool) {p : Placement} (base : BitVec 64) (s : State)
    (placed : p ∈ arm64ShaCalls) (pc : s.pc = base + BitVec.ofNat 64 (offset proof))
    (image : (program p base).CodeLoaded s.mem) (live : s.status = .Running) (read : Readable proof s) :
    let t := launch proof p base s
    LinkedExecution (fun _ : Unit => program p base) s (log proof p base s) t ∧
    t.pc = base - 5216#64 ∧ t.readReg64 .lr = base + (if proof then 368#64 else 248#64) ∧
    t.readReg64 .x0 = s.readReg64 .x26 * 48#64 + s.readReg64 (src proof) ∧
    t.readReg64 .x1 = s.readReg64 .x26 * 144#64 + s.mem.read64 (s.sp + slot proof) ∧
    t.sp = s.sp ∧ t.mem = s.mem ∧ t.status = .Running := by
  obtain ⟨ok,member⟩ := linked proof placed
  obtain ⟨inp,out,_,_,pos,sp,mem,health⟩ := effect proof s read
  have front := sequence ok pc image (health.trans live)
  have atCall : (runDecoded (ops proof) s).pc = base + BitVec.ofNat 64 (call proof).1 := by
    rw [pos,pc,BitVec.add_assoc,← BitVec.ofNat_add]
    rfl
  have edge := Calls.call_replay _ placed member atCall (by rw [mem];exact image) (health.trans live)
  rw [sp] at edge
  refine ⟨front.append edge,?_,?_,inp,out,sp,mem,health.trans live⟩
  · rw [BitVec.sub_eq_add_neg]
    rfl
  · cases proof <;> rfl

#print axioms placed_image
#print axioms sequence
#print axioms run
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PointArgs
