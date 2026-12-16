import Proofs.KzgComputeChallenge.RISCVHashSegment
open private transport_result from Proofs.KzgChallenge.RISCVSchedule
open private observations_count from Proofs.KzgChallenge.RISCVFull

set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 20000

namespace Crypto.Kzg.Challenge.RISCV64

open Crypto.Baseline Crypto.RISCV64.SailPort
open Crypto.RISCV64 (Addr Reg CPU Access BorrowAgreement MemorySchedule TimingProfile memoryEvent accessTrace callCode)
open Crypto.Poly1305.RISCV64 (Op Replay)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Kzg.FrFromDigest.RISCV64 (encode)


open Crypto.Kzg.ComputeChallenge (Delegated)
open Crypto.BlsFp6Mul.RISCV64 (view restrictMem view_mem restricted_read restricted_write)
open Crypto.Kzg.ComputeCells.RISCV64 (Readable)

variable {outer : BorrowScope}

structure Ambient {image : Image} {base : Addr} (c : FullInvocation image base) (outer : BorrowScope) where
  wide : Delegated outer (scope image base c.cpu)
  source : CPU
  seen : c.cpu = view (scope image base c.cpu) source
  schedule : MemorySchedule outer.protected
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine source
  placement : c.Placement
  ram : ∀ p, outer.protected p → RAMWindow p 1

def WideRemaining {image : Image} {base : Addr} {c : FullInvocation image base}
    (env : Ambient c outer) (a : Machine) (entry : CPU) (head sha edge early body late tail : List (List Access)) (out : CPU × Machine) : Prop :=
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

def WideScheduled {image : Image} {base : Addr} {c : FullInvocation image base}
    (env : Ambient c outer) (head sha edge early body late tail : List (List Access)) (out : CPU × Machine) : Prop :=
  ∃ a entry, ScalarRun env.schedule 0 env.machine env.source head a entry ∧
    WideRemaining env a entry head sha edge early body late tail out

def WideExecution {image : Image} {base : Addr} {c : FullInvocation image base}
    (env : Ambient c outer) (events : List (List Access)) (out : CPU × Machine) : Prop :=
  ∃ head sha edge early body late tail, WideScheduled env head sha edge early body late tail out ∧
    events = head ++ sha ++ edge ++ early ++ body ++ late ++ tail


structure OuterResult {image : Image} {base : Addr} {c : FullInvocation image base}
    (env : Ambient c outer) (actual : CPU) : Prop where
  value : Result c (view (scope image base c.cpu) actual)
  keeps : ∀ p, outer.protected p → ¬(scope image base c.cpu).exclusive p → actual.mem.cells p = env.source.mem.cells p
  readable : ∀ p, outer.protected p → Readable actual.mem env.source.mem p
  writable : ∀ p, outer.exclusive p → env.source.mem.canWrite p 1 = true → actual.mem.canWrite p 1 = true

private theorem lift_result {image : Image} {base : Addr} {c : FullInvocation image base}
    (env : Ambient c outer) {small serial actual : CPU} (res : Result c small)
    (eq : small = view (scope image base c.cpu) serial) (agree : BorrowAgreement outer.protected serial actual)
    (off : ∀ p, ¬(scope image base c.cpu).exclusive p → serial.mem.cells p = env.source.mem.cells p)
    (read : ∀ p, (scope image base c.cpu).protected p → small.mem.canRead p 1 = true)
    (write : ∀ p, (scope image base c.cpu).exclusive p → small.mem.canWrite p 1 = true) :
    OuterResult env actual := by
  have same : BorrowAgreement (scope image base c.cpu).protected small (view (scope image base c.cpu) actual) := by
    rw [eq]
    refine ⟨agree.pc,agree.registers,?_⟩
    intro p hit
    simp only [view_mem,restrictMem,agree.memory p (env.wide.protects p hit)]
  have keeps := fun p hit h => (agree.memory p hit).symm.trans (off p h)
  refine ⟨transport_result same res,keeps,?_,?_⟩
  · intro p hit ok
    by_cases own : (scope image base c.cpu).exclusive p
    · apply Readable.same (agree.memory p hit).symm
      have allowed := read p (.inr own)
      rw [eq,view_mem,restricted_read (fun i hi => by
        have zero : i = 0 := by omega
        subst i
        simpa using (show (scope image base c.cpu).protected p from .inr own))] at allowed
      exact allowed
    · exact Readable.same (keeps p hit own) ok
  · intro p hit ok
    by_cases own : (scope image base c.cpu).exclusive p
    · have allowed := write p own
      rw [eq,view_mem,restricted_write (fun i hi => by
        have zero : i = 0 := by omega
        subst i
        simpa using own)] at allowed
      simpa only [Arm64.Memory.canWrite,Arm64.Memory.allPerm,Arm64.Memory.perm,
        ← agree.memory p (.inr hit)] using allowed
    · simpa only [Arm64.Memory.canWrite,Arm64.Memory.allPerm,Arm64.Memory.perm,
        keeps p (.inr hit) own] using ok

theorem compose_wide {image : Image} {base : Addr} {c : FullInvocation image base} (env : Ambient c outer)
    {w inner hashed entry mid middle before out : CPU} {headOps edgeOps : List Op}
    {head sha edge early body late tail : List (List Access)}
    (h : HashPath c.toInvocation w headOps head sha inner hashed)
    {child : Digest.ChildInvocation (digestBase image base)}
    (d : DigestPath c h child edgeOps edge early body late entry mid middle before)
    (f : Finish c before out tail) :
    ∃ actual, WideScheduled env head sha edge early body late tail actual ∧ OuterResult env actual.1 ∧
      ∀ e ∈ head ++ sha ++ edge ++ early ++ body ++ late ++ tail, ∀ a ∈ e,
        CallAccess (scope image base c.cpu) (memoryEvent a) := by
  have initial := SharedFrame.initial c
  have hashedFrame := SharedFrame.after_sha h
  have entryFrame := hashedFrame.replay d.edgePath
  have midFrame := entryFrame.replay d.digest.wrapper
  have middleFrame := midFrame.replay d.digest.multiply
  have beforeFrame := middleFrame.replay d.digest.returnPath
  obtain ⟨rA,a, atSHA, headRun, viewA, sysA, eqA,seenA,offA⟩ := wide_fragment env.placement env.wide env.schedule env.ram .wrapper h.wrapper initial 0
    env.source env.seen (BorrowAgreement.refl _ _) env.board env.initial
  obtain ⟨rB,b, afterSHA, shaRun, viewB, eqB, sysB,seenB,offB⟩ := outer_sha h env.placement env.wide env.schedule
    head.length rA atSHA seenA eqA (env.board.of_system sysA) viewA
  have sysAB := sysA.trans sysB
  obtain ⟨rK,k, afterEdge, edgeRun, viewK, sysK, eqK,seenK,offK⟩ := wide_fragment env.placement env.wide env.schedule env.ram .wrapper d.edgePath hashedFrame
    (head.length + sha.length) rB seenB eqB (env.board.of_system sysAB) viewB
  have sysAK := sysAB.trans sysK
  obtain ⟨rL,l, afterEarly, earlyRun, viewL, sysL, eqL,seenL,offL⟩ := wide_fragment env.placement env.wide env.schedule env.ram .digest d.digest.wrapper entryFrame
    (head.length + sha.length + edge.length) rK seenK eqK (env.board.of_system sysAK) viewK
  have sysAL := sysAK.trans sysL
  obtain ⟨rM,m, afterBody, bodyRun, viewM, sysM, eqM,seenM,offM⟩ := wide_fragment env.placement env.wide env.schedule env.ram .multiply d.digest.multiply midFrame
    (head.length + sha.length + edge.length + early.length) rL seenL eqL (env.board.of_system sysAL) viewL
  have sysAM := sysAL.trans sysM
  obtain ⟨rN,n, afterLate, lateRun, viewN, sysN, eqN,seenN,offN⟩ := wide_fragment env.placement env.wide env.schedule env.ram .digest d.digest.returnPath middleFrame
    (head.length + sha.length + edge.length + early.length + body.length) rM seenM eqM (env.board.of_system sysAM) viewM
  have sysAN := sysAM.trans sysN
  obtain ⟨rFinal,final, actual, tailRun, viewFinal, sysFinal, eqFinal,seenFinal,offFinal⟩ := wide_fragment env.placement env.wide env.schedule env.ram .wrapper f.path beforeFrame
    (head.length + sha.length + edge.length + early.length + body.length + late.length) rN seenN eqN (env.board.of_system sysAN) viewN
  refine ⟨(actual, final), ⟨a, atSHA, headRun, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h, shaRun,
    edgeRun, earlyRun, bodyRun, lateRun, tailRun⟩, viewFinal, sysAN.trans sysFinal⟩, ?_, ?_⟩
  · apply lift_result env f.result seenFinal eqFinal
    · intro p notOwned
      exact (offFinal p notOwned).trans ((offN p notOwned).trans ((offM p notOwned).trans
        ((offL p notOwned).trans ((offK p notOwned).trans ((offB p notOwned).trans (offA p notOwned))))))
    · intro p hit
      exact replay_readable f.path p 1 (replay_readable d.digest.returnPath p 1
        (replay_readable d.digest.multiply p 1 (replay_readable d.digest.wrapper p 1
        (replay_readable d.edgePath p 1 ((h.serial.permissions p 1).2
        (replay_readable h.wrapper p 1 (c.readable p hit)))))))
    · intro p hit
      rw [replay_writable f.path,replay_writable d.digest.returnPath,replay_writable d.digest.multiply,
        replay_writable d.digest.wrapper,replay_writable d.edgePath,(h.serial.permissions p 1).1,
        replay_writable h.wrapper]
      exact c.writable p hit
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

theorem wide_call {image : Image} {base : Addr} (c : FullInvocation image base) (env : Ambient c outer) :
    ∃ out events, Trace c events ∧ WideExecution env events out ∧ events.length ≤ stepBound ∧ OuterResult env out.1 ∧
      ∀ e ∈ events, ∀ a ∈ e, CallAccess (scope image base c.cpu) (memoryEvent a) := by
  obtain ⟨w, headOps, head, sha, inner, hashed, hash⟩ := runs_hash c.toInvocation
  obtain ⟨child, edgeOps, edge, early, body, late, entry, mid, middle, before, digest⟩ := runs_digest c hash
  obtain ⟨serial, tail, finished⟩ := finish digest
  obtain ⟨actual, executed, result, allowed⟩ := compose_wide env hash digest finished
  have edgeCount : edge.length = 5 := by
    rw [digest.shape, List.length_append, observations_count, (exact_callee_args image).2]
    rfl
  have shaCount := hash.length
  rw [message_size] at shaCount
  have childCount : (early ++ body ++ late).length = Crypto.Kzg.FrFromDigest.RISCV64.stepBound := by
    simp only [List.length_append, digest.digest.wrapper.event_count, digest.digest.multiply.event_count,
      digest.digest.returnPath.event_count, Crypto.Kzg.FrFromDigest.RISCV64.stepBound]
  have size : (head ++ sha ++ edge ++ early ++ body ++ late ++ tail).length ≤ stepBound := by
    simp only [List.length_append] at childCount ⊢
    rw [hash.count, shaCount, edgeCount, finished.count]
    unfold stepBound
    omega
  exact ⟨actual, _, ⟨head, sha, edge, early, body, late, tail, w, inner, hashed, entry, mid, middle, before, serial,
      headOps, edgeOps, hash, child, digest, finished, rfl⟩,
    ⟨head, sha, edge, early, body, late, tail, executed, rfl⟩, size, result, allowed⟩

#print axioms wide_call

end Crypto.Kzg.Challenge.RISCV64
