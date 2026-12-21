import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVDigestConnect
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 20000

namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Digest
open Crypto.Kzg.CellChallenge.RISCV64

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

theorem resume {image : Image} {base : Addr} {c : FullInvocation image base} (env : Ambient c outer)
    {s inner hashed entry mid middle before out : CPU} {ops : List Op}
    {initialEvents hashEdge sha edge start body finish tail : List (List Access)}
    (prior : Replay image.chunks base c.cpu ops initialEvents s)
    (h : NativeHashLinked c.toInvocation s inner hashed hashEdge sha)
    (d : NativeDigestLinked c hashed entry mid middle before edge start body finish)
    (leave : Replay image.chunks base before returnOps tail out) :
    ∃ actual, WideScheduled env (initialEvents ++ hashEdge) sha edge start body finish tail inner actual ∧
      (∃ serial, out = view c.toInvocation.scope serial ∧
        (∀ p, ¬c.toInvocation.scope.exclusive p → serial.mem.cells p = env.source.mem.cells p) ∧
        BorrowAgreement outer.protected serial actual.1) ∧ SharedFrame c out := by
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
  obtain ⟨rA,a, atSHA, headRun, viewA, sysA, eqA,seenA,offA⟩ := wide_fragment env.placement env.wide env.schedule env.ram .wrapper prefixPath initial env.firstTick
    env.source env.seen env.agrees env.board env.initial
  obtain ⟨rB,b, afterSHA, shaRun, viewB, eqB, sysB,seenB,offB⟩ := outer_sha h childFrame env.placement env.wide env.schedule
    (env.firstTick + head.length) rA atSHA seenA eqA (env.board.of_system sysA) viewA
  have sysAB := sysA.trans sysB
  obtain ⟨rK,k, afterEdge, edgeRun, viewK, sysK, eqK,seenK,offK⟩ := wide_fragment env.placement env.wide env.schedule env.ram .wrapper d.edgePath hashedFrame
    (env.firstTick + head.length + sha.length) rB seenB eqB (env.board.of_system sysAB) viewB
  have sysAK := sysAB.trans sysK
  obtain ⟨rL,l, afterEarly, earlyRun, viewL, sysL, eqL,seenL,offL⟩ := wide_fragment env.placement env.wide env.schedule env.ram .digest digest.wrapper entryFrame
    (env.firstTick + head.length + sha.length + edge.length) rK seenK eqK (env.board.of_system sysAK) viewK
  have sysAL := sysAK.trans sysL
  obtain ⟨rM,m, afterBody, bodyRun, viewM, sysM, eqM,seenM,offM⟩ := wide_fragment env.placement env.wide env.schedule env.ram .multiply digest.multiply middleFrame
    (env.firstTick + head.length + sha.length + edge.length + start.length) rL seenL eqL (env.board.of_system sysAL) viewL
  have sysAM := sysAL.trans sysM
  obtain ⟨rN,n, afterLate, lateRun, viewN, sysN, eqN,seenN,offN⟩ := wide_fragment env.placement env.wide env.schedule env.ram .digest digest.returnPath productFrame
    (env.firstTick + head.length + sha.length + edge.length + start.length + body.length) rM seenM eqM (env.board.of_system sysAM) viewM
  have sysAN := sysAM.trans sysN
  obtain ⟨rFinal,final, actual, tailRun, viewFinal, sysFinal, eqFinal,seenFinal,offFinal⟩ := wide_fragment env.placement env.wide env.schedule env.ram .wrapper leave beforeFrame
    (env.firstTick + head.length + sha.length + edge.length + start.length + body.length + finish.length) rN seenN eqN (env.board.of_system sysAN) viewN
  refine ⟨(actual, final), ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, headRun, shaRun,
    edgeRun, earlyRun, bodyRun, lateRun, tailRun⟩, viewFinal, sysAN.trans sysFinal⟩, ?_, ?_⟩
  · refine ⟨rFinal,seenFinal,?_,eqFinal⟩
    intro p notOwned
    exact (offFinal p notOwned).trans ((offN p notOwned).trans ((offM p notOwned).trans
        ((offL p notOwned).trans ((offK p notOwned).trans ((offB p notOwned).trans (offA p notOwned))))))
  · exact beforeFrame.replay leave

#print axioms resume
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Digest
