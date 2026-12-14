import Proofs.KzgCellChallenge.RISCVShaPlacement
import Proofs.KzgCellChallenge.RISCVFinish
import Proofs.KzgChallenge.RISCVScheduleSegment

namespace Crypto.Kzg.CellChallenge.RISCV64

open Crypto.Baseline Crypto.RISCV64.SailPort
open Crypto.RISCV64 (Addr Reg CPU Access BorrowAgreement MemorySchedule TimingProfile memoryEvent accessTrace callCode)
open Crypto.Poly1305.RISCV64 (Op Replay)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Kzg.FrFromDigest.RISCV64 (encode)

structure FullInvocation.Environment {image : Image} {base : Addr} (c : FullInvocation image base) where
  schedule : MemorySchedule c.toInvocation.scope.protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick state, EnvironmentAccess c.toInvocation.scope (event tick state)
  machine : Machine
  board : ScalarBoard machine
  firstTick : Nat
  first : CPU
  agrees : BorrowAgreement c.toInvocation.scope.protected c.cpu first
  initial : StateAgrees machine first
  placement : c.Placement

abbrev ScalarRun {P : Addr → Prop} (schedule : MemorySchedule P) :=
  OpSchedule polyInstruction Op.width Op.step Op.accesses schedule

def unitTiming : TimingProfile := ⟨fun _ _ => 1, fun _ _ _ => 1, fun _ _ => rfl⟩

private theorem run_fragment {image : Image} {base : Addr} {c : FullInvocation image base}
    (env : c.Environment) (i : Code) {s t out : CPU} {ops : List Op} {events : List (List Access)}
    (path : Replay (i.bytes image) (i.address image base) s ops events out)
    (frame : SharedFrame c s) (tick : Nat) (agree : BorrowAgreement c.toInvocation.scope.protected s t)
    {m : Machine} (board : ScalarBoard m) (view : StateAgrees m t) :
    ∃ final actual, ScalarRun env.schedule tick m t events final actual ∧ StateAgrees final actual ∧
      SystemRegistersAgree m final ∧ BorrowAgreement c.toInvocation.scope.protected out actual := by
  obtain ⟨loaded, place⟩ := placed_code env.placement frame i
  have held := c.held_image i
  have rights := c.permissions.preserved frame.permissions
  cases i
  · exact schedule_segment path _ rights env.schedule tick agree loaded place held (placed_byte env.placement) board view
  · exact Crypto.Kzg.Challenge.RISCV64.schedule_segment path _ rights env.schedule tick agree loaded place held
      (placed_byte env.placement) Crypto.Kzg.FrFromDigest.RISCV64.wrapper_valid
      Crypto.Kzg.FrFromDigest.RISCV64.sail_certificate board view
  · exact Crypto.Kzg.Challenge.RISCV64.schedule_segment path _ rights env.schedule tick agree loaded place held
      (placed_byte env.placement) Crypto.Kzg.FrMul.RISCV64.operand_forms
      Crypto.Kzg.FrMul.RISCV64.sail_certificate board view

def Scheduled {image : Image} {base : Addr} {c : FullInvocation image base} (env : c.Environment)
    (head sha edge start body finish tail : List (List Access)) (inner : CPU) (out : CPU × Machine) : Prop :=
  (∃ entry hashed before middle multiplied done : CPU,
    ∃ a b k l m n : Machine,
      ScalarRun env.schedule env.firstTick env.machine env.first head a entry ∧
      runScheduled env.schedule unitTiming (env.firstTick + head.length) a entry sha.length =
        some (b, hashed, accessTrace (callCode c.args.sha.bytes.size) inner,
          unitTiming.runCost (callCode c.args.sha.bytes.size) inner) ∧
      ScalarRun env.schedule (env.firstTick + head.length + sha.length) b hashed edge k before ∧
      ScalarRun env.schedule (env.firstTick + head.length + sha.length + edge.length) k before start l middle ∧
      ScalarRun env.schedule (env.firstTick + head.length + sha.length + edge.length + start.length) l middle body m multiplied ∧
      ScalarRun env.schedule (env.firstTick + head.length + sha.length + edge.length + start.length + body.length) m multiplied finish n done ∧
      ScalarRun env.schedule (env.firstTick + head.length + sha.length + edge.length + start.length + body.length + finish.length)
        n done tail out.2 out.1) ∧
  StateAgrees out.2 out.1 ∧ SystemRegistersAgree env.machine out.2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
private theorem transport_result {image : Image} {base : Addr} {c : FullInvocation image base}
    {s t : CPU} (agree : BorrowAgreement c.toInvocation.scope.protected s t)
    (r : Result c s) : Result c t := by
  let result : Region := ⟨c.cpu.reg 10#5, 32⟩
  have reg (i : Reg) : t.reg i = s.reg i := by
    unfold CPU.reg
    rw [← agree.registers]
  have member : result ∈ exclusive c.args (c.cpu.reg 10#5) (c.cpu.reg 12#5) (frame c.cpu) := by simp [result, exclusive]
  have valid := c.geometry.valid _ (List.mem_append_right _ member)
  have limb (off : Nat) (within : off + 8 ≤ 32) :
      t.mem.read64 (result.base + BitVec.ofNat 64 off) = s.mem.read64 (result.base + BitVec.ofNat 64 off) := by
    apply read64_eq_of_cells
    intro j
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (agree.memory _ (.inr ⟨_, member, caller_region_contains_offset _ valid _
      (by change off + j.val < 32; have := j.isLt; omega)⟩)).symm
  have low := limb 0 (by decide)
  simp only [BitVec.add_zero] at low
  refine ⟨(reg _).trans r.success, ?_, agree.pc.symm.trans r.pc, (reg _).trans r.sp, fun i => (reg _).trans (r.saved i),
    fun i hi => (reg _).trans (r.fixed i hi), fun p held outer => (agree.memory _ held).symm.trans (r.frame p held outer)⟩
  unfold readLimbs
  rw [low, limb 8 (by decide), limb 16 (by decide), limb 24 (by decide)]
  exact r.value

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem compose_schedule {image : Image} {base : Addr} {c : FullInvocation image base} (env : c.Environment)
    {s inner hashed entry mid middle before out : CPU} {ops : List Op}
    {initialEvents hashEdge sha edge start body finish tail : List (List Access)}
    (prior : Replay image.chunks base c.cpu ops initialEvents s)
    (h : NativeHashLinked c.toInvocation s inner hashed hashEdge sha)
    (d : NativeDigestLinked c hashed entry mid middle before edge start body finish)
    (leave : Replay image.chunks base before returnOps tail out) (finished : Result c out) :
    ∃ actual, Scheduled env (initialEvents ++ hashEdge) sha edge start body finish tail inner actual ∧
      Result c actual.1 ∧
      ∀ e ∈ (initialEvents ++ hashEdge) ++ sha ++ edge ++ start ++ body ++ finish ++ tail,
        ∀ a ∈ e, CallAccess c.toInvocation.scope (memoryEvent a) := by
  obtain ⟨child, projected, digest⟩ := d.child
  have initial := SharedFrame.initial c
  have prefixPath := prior.append h.wrapper
  have childFrame := initial.replay prefixPath
  have hashedFrame := childFrame.after_sha h
  have entryFrame := hashedFrame.replay d.edgePath
  have middleFrame := entryFrame.replay digest.wrapper
  have productFrame := middleFrame.replay digest.multiply
  have beforeFrame := productFrame.replay digest.returnPath
  let head := initialEvents ++ hashEdge
  obtain ⟨a, atSHA, headRun, viewA, sysA, eqA⟩ := run_fragment env .wrapper prefixPath initial env.firstTick
    env.agrees env.board env.initial
  obtain ⟨place, held⟩ := sha_placement h env.placement childFrame
  obtain ⟨b, afterSHA, shaRun, viewB, eqB, sysB⟩ := scheduled_hash h place held env.schedule unitTiming
    (env.firstTick + head.length) atSHA eqA (env.board.of_system sysA) viewA
  have sysAB := sysA.trans sysB
  obtain ⟨k, afterEdge, edgeRun, viewK, sysK, eqK⟩ := run_fragment env .wrapper d.edgePath hashedFrame
    (env.firstTick + head.length + sha.length) eqB (env.board.of_system sysAB) viewB
  have sysAK := sysAB.trans sysK
  obtain ⟨l, afterStart, startRun, viewL, sysL, eqL⟩ := run_fragment env .digest digest.wrapper entryFrame
    (env.firstTick + head.length + sha.length + edge.length) eqK (env.board.of_system sysAK) viewK
  have sysAL := sysAK.trans sysL
  obtain ⟨m, afterBody, bodyRun, viewM, sysM, eqM⟩ := run_fragment env .multiply digest.multiply middleFrame
    (env.firstTick + head.length + sha.length + edge.length + start.length) eqL (env.board.of_system sysAL) viewL
  have sysAM := sysAL.trans sysM
  obtain ⟨n, afterFinish, finishRun, viewN, sysN, eqN⟩ := run_fragment env .digest digest.returnPath productFrame
    (env.firstTick + head.length + sha.length + edge.length + start.length + body.length) eqM (env.board.of_system sysAM) viewM
  have sysAN := sysAM.trans sysN
  obtain ⟨f, actual, tailRun, viewFinal, sysFinal, eqFinal⟩ := run_fragment env .wrapper leave beforeFrame
    (env.firstTick + head.length + sha.length + edge.length + start.length + body.length + finish.length) eqN
    (env.board.of_system sysAN) viewN
  refine ⟨(actual, f), ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, headRun, shaRun,
    edgeRun, startRun, bodyRun, finishRun, tailRun⟩, viewFinal, sysAN.trans sysFinal⟩,
    transport_result eqFinal finished, ?_⟩
  intro e he a access
  simp only [List.mem_append] at he
  rcases he with (((((((pre | jumpSHA) | hash) | transfer) | begin) | mul) | restore) | returning)
  · exact prior.borrowed_accesses c.permissions e pre a access
  · exact prefixPath.borrowed_accesses c.permissions e (List.mem_append_right _ jumpSHA) a access
  · exact h.path.borrowed_accesses _ (c.permissions.preserved childFrame.permissions) e hash a access
  · exact d.edgePath.borrowed_accesses (c.permissions.preserved hashedFrame.permissions) e transfer a access
  · exact digest.wrapper.borrowed_accesses (c.permissions.preserved entryFrame.permissions) e begin a access
  · exact digest.multiply.borrowed_accesses (c.permissions.preserved middleFrame.permissions) e mul a access
  · exact digest.returnPath.borrowed_accesses (c.permissions.preserved productFrame.permissions) e restore a access
  · exact leave.borrowed_accesses (c.permissions.preserved beforeFrame.permissions) e returning a access

end Crypto.Kzg.CellChallenge.RISCV64
