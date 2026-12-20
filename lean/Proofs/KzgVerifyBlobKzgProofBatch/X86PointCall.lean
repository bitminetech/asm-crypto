import Proofs.KzgVerifyBlobKzgProofBatch.X86PointArgs
import Proofs.KzgCellChallenge.X86Replay

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 40000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.PointArgs
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (Event linear)
open Crypto.X86_64.Linked (Family LinkedReplay CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded fetch_loaded)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.Kzg.BatchImages.X86_64 (decodeChunk)
open Crypto.Kzg.CellChallenge.X86_64 (Form observes supported supported_form eventsFor Ready word_linear)
open Crypto.ChaCha20.X86_64 (execute)

def family (image : List (Array UInt8)) (base : Val) : Family Unit :=
  {Crypto.Kzg.CellChallenge.X86_64.family .linuxProbe base with
    bytes := fun _ => image
    decoder := fun _ => decodeChunk}

def checkSequence (image : List (Array UInt8)) : Nat → List Instr → Bool
  | _, [] => true
  | off, i :: tail =>
    decide (off < 2 ^ 64 ∧
      Crypto.X86_64.FieldReplay.decodeAt decodeChunk image off = some i) &&
      supported i && (tail.isEmpty || linear i) &&
      checkSequence image (off + i.len) tail

theorem replay_sequence {image : List (Array UInt8)} {base : Val} {authority : Authority}
    {ops : List Instr} {off : Nat} {s : Cpu}
    (check : checkSequence image off ops = true)
    (pc : s.rip = base + BitVec.ofNat 64 off)
    (text : CodeAuthority image base authority) (code : loaded image base s)
    (ready : Ready authority s ops) :
    ∃ events, LinkedReplay (family image base) authority s events (X86.run ops s) ∧
      events.length = ops.length ∧ events = eventsFor ops s := by
  induction ops generalizing off s with
  | nil => exact ⟨[], .nil _, rfl, rfl⟩
  | cons i tail ih =>
    simp only [checkSequence, Bool.and_eq_true, decide_eq_true_eq] at check
    obtain ⟨⟨⟨⟨small, parsed⟩, legal⟩, linearTail⟩, further⟩ := check
    obtain ⟨live, ⟨a, shown, rights⟩, rest⟩ := ready
    have choices := supported_form legal
    have form : Form i := by
      rcases choices with scalar | ⟨d, r, imm, len, rfl⟩ | rfl | rfl
      · exact .scalar scalar
      · exact .multiply d r imm len
      · exact .reverse
      · exact .payload
    have head : LinkedReplay (family image base) authority s [(s.rip,i,a)] (step i s) :=
      .step (family := family image base) (r := ()) live (fetch_loaded code pc small parsed)
        form shown rights (.nil _)
    cases tail with
    | nil => exact ⟨_, head, rfl, by simp [eventsFor, shown]⟩
    | cons next tail =>
      have allowed : linear i = true := by simpa using linearTail
      have nextPC : (step i s).rip = s.rip + BitVec.ofNat 64 i.len := by
        rcases choices with scalar | ⟨d, r, imm, len, rfl⟩ | rfl | rfl
        · exact Crypto.X86_64.linear_pc scalar live rest.1 allowed
        · rw [step_imulr _ _ _ _ live (by decide) rfl]
        · exact (word_linear _ live).1
        · exact (word_linear _ live).2
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add] at nextPC
      obtain ⟨events, ran, len, obs⟩ := ih further nextPC (head.keeps_code text code) rest
      refine ⟨_, head.append ran, ?_, ?_⟩
      · simp [len]
      · simp [eventsFor, shown, obs]


theorem checked (proof adx : Bool) {p : Placement} (placed : p ∈ Calls.profiles adx) :
    checkSequence (Calls.bytes adx p) (offset proof) (ops proof) = true := by
  have all : (Calls.profiles adx).all (fun q =>
      checkSequence (Calls.bytes adx q) (offset proof) (ops proof)) = true := by
    cases adx <;> cases proof <;> decide +kernel
  exact List.all_eq_true.mp all _ placed

theorem trace (proof : Bool) (s : Cpu) (live : s.ms = none) : eventsFor (ops proof) s = log proof s := by
  rw [← events proof s live]
  cases proof <;> rfl

def launch (proof : Bool) (p : Placement) (base : Val) (s : Cpu) :=
  Calls.entered p (call proof) base (execute (ops proof) s)

def fullLog (proof : Bool) (p : Placement) (s : Cpu) :=
  log proof s ++ [(s.rip + BitVec.ofNat 64 (size proof),Calls.call p (call proof),Calls.callPush s)]

theorem run (proof adx : Bool) {p : Placement} (base : Val) (s : Cpu) (rights : Authority)
    (placed : p ∈ Calls.profiles adx) (pc : s.rip = base + BitVec.ofNat 64 (offset proof))
    (image : loaded (Calls.bytes adx p) base s) (text : CodeAuthority (Calls.bytes adx p) base rights)
    (live : s.ms = none) (ready : Ready rights s (ops proof))
    (can : canonical (target p (call proof) base) = true)
    (push : PermittedAccesses rights (execute (ops proof) s) (Calls.call p (call proof)) (Calls.callPush s)) :
    let t := launch proof p base s
    LinkedReplay (family (Calls.bytes adx p) base) rights s (fullLog proof p s) t ∧
    t.rip = base - 7136#64 ∧ sp t = sp s - 8#64 ∧
    t.regs.get .rdi = index proof s * 48#64 + src proof s ∧
    t.regs.get .rsi = index proof s * 144#64 + dst proof s ∧
    t.mem = s.mem.writeSize .q (sp s - 8#64) (base + if proof then 418#64 else 243#64) ∧ t.ms = none := by
  obtain ⟨_,front,_,obs⟩ := replay_sequence (checked proof adx placed) pc text image ready
  rw [obs,trace _ _ live] at front
  let u := execute (ops proof) s
  have path : LinkedReplay (family (Calls.bytes adx p) base) rights s (log proof s) u := front
  obtain ⟨inp,out,_,pos,stack,mem,health⟩ := effect proof s live
  have atCall : u.rip = base + BitVec.ofNat 64 (call proof).1 := by
    unfold u
    rw [pos,pc,BitVec.add_assoc,← BitVec.ofNat_add]
    rfl
  obtain ⟨fit,ok⟩ := extract (Calls.all_sites adx) placed (linked proof adx placed).2
  have dec : Crypto.X86_64.FieldReplay.decodeAt decodeChunk (Calls.bytes adx p)
      (call proof).1 = some (Calls.call p (call proof)) := of_decide_eq_true ok
  have fetch := fetch_loaded (path.keeps_code text image) atCall fit dec
  have edge : LinkedReplay (family (Calls.bytes adx p) base) rights u
      [(u.rip,Calls.call p (call proof),Calls.callPush u)] (step (Calls.call p (call proof)) u) :=
    .step (family := family (Calls.bytes adx p) base) (r := ()) health fetch (.direct _) rfl
      (by rw [show Calls.callPush u = Calls.callPush s by unfold Calls.callPush; unfold sp at stack; rw [stack]]
          exact push) (.nil _)
  rw [Calls.call_effect _ _ _ atCall health can] at edge
  have logPc : u.rip = s.rip + BitVec.ofNat 64 (size proof) := pos
  have same : Calls.callPush u = Calls.callPush s := by
    unfold Calls.callPush u
    unfold sp at stack
    rw [stack]
  rw [same,logPc] at edge
  refine ⟨path.append edge,?_,?_,?_,?_,?_,health⟩
  · rw [BitVec.sub_eq_add_neg]
    rfl
  all_goals simp (config := {decide := true}) [launch,Calls.entered,sp,Regs.get_set_ne,
    mem,show (execute (ops proof) s).regs.get .rsp = s.regs.get .rsp from stack,inp,out]
  all_goals cases proof <;> rfl

#print axioms replay_sequence
#print axioms checked
#print axioms trace
#print axioms run
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.PointArgs
