import Proofs.KzgChallenge.RISCVCodePlacement
import Proofs.KzgChallenge.RISCVReturn

namespace Crypto.Kzg.Challenge.RISCV64

open Crypto.Baseline Crypto.RISCV64.SailPort
open Crypto.RISCV64 (Addr Reg CPU Access BorrowAgreement MemorySchedule TimingProfile memoryEvent accessTrace callCode)
open Crypto.Poly1305.RISCV64 (Op Replay)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Kzg.FrFromDigest.RISCV64 (encode)

structure FullInvocation.Environment {image : Image} {base : Addr} (c : FullInvocation image base) where
  schedule : MemorySchedule (scope image base c.cpu).protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick state, EnvironmentAccess (scope image base c.cpu) (event tick state)
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine c.cpu
  placement : c.Placement

abbrev ScalarRun {P : Addr → Prop} (schedule : MemorySchedule P) :=
  OpSchedule polyInstruction Op.width Op.step Op.accesses schedule

def unitTiming : TimingProfile := ⟨fun _ _ => 1, fun _ _ _ => 1, fun _ _ => rfl⟩

private theorem run_fragment {image : Image} {base : Addr} {c : FullInvocation image base}
    (env : c.Environment) (i : Code) {s t out : CPU} {ops : List Op} {events : List (List Access)}
    (path : Replay (i.bytes image) (i.address image base) s ops events out)
    (frame : SharedFrame c s) (tick : Nat) (agree : BorrowAgreement (scope image base c.cpu).protected s t)
    {m : Machine} (board : ScalarBoard m) (view : StateAgrees m t) :
    ∃ final actual, ScalarRun env.schedule tick m t events final actual ∧ StateAgrees final actual ∧
      SystemRegistersAgree m final ∧ BorrowAgreement (scope image base c.cpu).protected out actual := by
  obtain ⟨loaded, place⟩ := placed_code env.placement frame i
  have held := c.held_image i
  have rights := c.permissions.preserved frame.permissions
  cases i
  · exact schedule_segment path _ rights env.schedule tick agree loaded place held (placed_byte env.placement)
      (wrapper_valid image) (sail_certificate image) board view
  · exact schedule_segment path _ rights env.schedule tick agree loaded place held (placed_byte env.placement)
      Crypto.Kzg.FrFromDigest.RISCV64.wrapper_valid Crypto.Kzg.FrFromDigest.RISCV64.sail_certificate board view
  · exact schedule_segment path _ rights env.schedule tick agree loaded place held (placed_byte env.placement)
      Crypto.Kzg.FrMul.RISCV64.operand_forms Crypto.Kzg.FrMul.RISCV64.sail_certificate board view

def Remaining {image : Image} {base : Addr} {c : FullInvocation image base}
    (env : c.Environment) (a : Machine) (entry : CPU) (head sha edge early body late tail : List (List Access)) (out : CPU × Machine) : Prop :=
  (∃ hashed before middle multiplied done : CPU,
    ∃ b k l m n : Machine,
    ∃ serialEntry : CPU,
    ∃ w ops serialOut, ∃ _h : HashPath c.toInvocation w ops head sha serialEntry serialOut,
      runScheduled env.schedule unitTiming head.length a entry sha.length =
        some (b, hashed, accessTrace (callCode (message c.blob c.commitment).bytes.size) serialEntry,
          unitTiming.runCost (callCode (message c.blob c.commitment).bytes.size) serialEntry) ∧
      ScalarRun env.schedule (head.length + sha.length) b hashed edge k before ∧
      ScalarRun env.schedule (head.length + sha.length + edge.length) k before early l middle ∧
      ScalarRun env.schedule (head.length + sha.length + edge.length + early.length) l middle body m multiplied ∧
      ScalarRun env.schedule (head.length + sha.length + edge.length + early.length + body.length) m multiplied late n done ∧
      ScalarRun env.schedule (head.length + sha.length + edge.length + early.length + body.length + late.length)
        n done tail out.2 out.1) ∧
  StateAgrees out.2 out.1 ∧ SystemRegistersAgree env.machine out.2

def Scheduled {image : Image} {base : Addr} {c : FullInvocation image base}
    (env : c.Environment) (head sha edge early body late tail : List (List Access)) (out : CPU × Machine) : Prop :=
  ∃ a entry, ScalarRun env.schedule 0 env.machine c.cpu head a entry ∧
    Remaining env a entry head sha edge early body late tail out

private theorem transport_result {image : Image} {base : Addr} {c : FullInvocation image base}
    {s t : CPU} (agree : BorrowAgreement (scope image base c.cpu).protected s t)
    (r : Result c s) : Result c t := by
  have reg (i : Reg) : t.reg i = s.reg i := by
    unfold CPU.reg
    rw [← agree.registers]
  have member : resultRegion c.cpu ∈ exclusiveRegions c.cpu := by simp [exclusiveRegions]
  have valid := c.valid _ (List.mem_append_right _ member)
  have limb (off : Nat) (within : off + 8 ≤ 32) :
      t.mem.read64 ((resultRegion c.cpu).base + BitVec.ofNat 64 off) =
        s.mem.read64 ((resultRegion c.cpu).base + BitVec.ofNat 64 off) := by
    apply read64_eq_of_cells
    intro j
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (agree.memory _ (.inr ⟨_, member, caller_region_contains_offset _ valid _
      (by change off + j.val < 32; have := j.isLt; omega)⟩)).symm
  have low := limb 0 (by decide)
  simp only [BitVec.add_zero] at low
  refine ⟨(reg _).trans r.success, ?_, agree.pc.symm.trans r.pc, (reg _).trans r.stack, fun i => (reg _).trans (r.saved i),
    fun i hi => (reg _).trans (r.fixed i hi), fun p held outer => (agree.memory _ held).symm.trans (r.frame p held outer)⟩
  unfold readLimbs
  rw [low, limb 8 (by decide), limb 16 (by decide), limb 24 (by decide)]
  exact r.value

theorem compose_schedule {image : Image} {base : Addr} {c : FullInvocation image base} (env : c.Environment)
    {w inner hashed entry mid middle before out : CPU} {headOps edgeOps : List Op}
    {head sha edge early body late tail : List (List Access)}
    (h : HashPath c.toInvocation w headOps head sha inner hashed)
    {child : Digest.ChildInvocation (digestBase image base)}
    (d : DigestPath c h child edgeOps edge early body late entry mid middle before)
    (f : Finish c before out tail) :
    ∃ actual, Scheduled env head sha edge early body late tail actual ∧ Result c actual.1 ∧
      ∀ e ∈ head ++ sha ++ edge ++ early ++ body ++ late ++ tail, ∀ a ∈ e,
        CallAccess (scope image base c.cpu) (memoryEvent a) := by
  have initial := SharedFrame.initial c
  have hashedFrame := SharedFrame.after_sha h
  have entryFrame := hashedFrame.replay d.edgePath
  have midFrame := entryFrame.replay d.digest.wrapper
  have middleFrame := midFrame.replay d.digest.multiply
  have beforeFrame := middleFrame.replay d.digest.returnPath
  obtain ⟨a, atSHA, headRun, viewA, sysA, eqA⟩ := run_fragment env .wrapper h.wrapper initial 0
    (BorrowAgreement.refl _ _) env.board env.initial
  obtain ⟨place, held⟩ := sha_placement h env.placement
  obtain ⟨b, afterSHA, shaRun, viewB, eqB, sysB⟩ := scheduled_hash h place held env.schedule unitTiming
    head.length atSHA eqA (env.board.of_system sysA) viewA
  have sysAB := sysA.trans sysB
  obtain ⟨k, afterEdge, edgeRun, viewK, sysK, eqK⟩ := run_fragment env .wrapper d.edgePath hashedFrame
    (head.length + sha.length) eqB (env.board.of_system sysAB) viewB
  have sysAK := sysAB.trans sysK
  obtain ⟨l, afterEarly, earlyRun, viewL, sysL, eqL⟩ := run_fragment env .digest d.digest.wrapper entryFrame
    (head.length + sha.length + edge.length) eqK (env.board.of_system sysAK) viewK
  have sysAL := sysAK.trans sysL
  obtain ⟨m, afterBody, bodyRun, viewM, sysM, eqM⟩ := run_fragment env .multiply d.digest.multiply midFrame
    (head.length + sha.length + edge.length + early.length) eqL (env.board.of_system sysAL) viewL
  have sysAM := sysAL.trans sysM
  obtain ⟨n, afterLate, lateRun, viewN, sysN, eqN⟩ := run_fragment env .digest d.digest.returnPath middleFrame
    (head.length + sha.length + edge.length + early.length + body.length) eqM (env.board.of_system sysAM) viewM
  have sysAN := sysAM.trans sysN
  obtain ⟨final, actual, tailRun, viewFinal, sysFinal, eqFinal⟩ := run_fragment env .wrapper f.path beforeFrame
    (head.length + sha.length + edge.length + early.length + body.length + late.length) eqN (env.board.of_system sysAN) viewN
  refine ⟨(actual, final), ⟨a, atSHA, headRun, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h, shaRun,
    edgeRun, earlyRun, bodyRun, lateRun, tailRun⟩, viewFinal, sysAN.trans sysFinal⟩, transport_result eqFinal f.result, ?_⟩
  intro e he access ha
  simp only [List.mem_append] at he
  rcases he with ((((((front | hash) | atEdge) | pre) | mul) | post) | leave)
  · exact h.wrapper.borrowed_accesses c.permissions e front access ha
  · exact h.serial.borrowed_accesses _ (c.permissions.preserved (replay_permissions h.wrapper)) e hash access ha
  · exact d.edgePath.borrowed_accesses (c.permissions.preserved hashedFrame.permissions) e atEdge access ha
  · exact d.digest.wrapper.borrowed_accesses (c.permissions.preserved entryFrame.permissions) e pre access ha
  · exact d.digest.multiply.borrowed_accesses (c.permissions.preserved midFrame.permissions) e mul access ha
  · exact d.digest.returnPath.borrowed_accesses (c.permissions.preserved middleFrame.permissions) e post access ha
  · exact f.path.borrowed_accesses (c.permissions.preserved beforeFrame.permissions) e leave access ha

end Crypto.Kzg.Challenge.RISCV64
