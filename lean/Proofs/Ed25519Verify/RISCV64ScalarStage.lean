import Proofs.Ed25519Verify.RISCV64ScalarInput

namespace Crypto.Ed25519.Verify.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.SailPort
open Crypto.Ed25519.FePow.RISCV64 (fieldAt)
open Crypto.Ed25519.ScalarReduce (modulusWords)
open Crypto.Ed25519.ScalarReduce.RISCV64 (poolRegion)
open Crypto.Ed25519.PublicKey.RISCV64 (observePolyCode observePolyCode_length)
open Crypto.Ed25519.PublicKey.RISCV64.Qualified (Environment)
open EthLib.Base.ByteOrder (ofLE)

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem scalar_stage_pair {base scopeL scopeR s t text}
    {a : EntryInput base scopeL s text} {b : EntryInput base scopeR t text}
    {envL envR tickL tickR m n beginL beginR nowL nowR l r pre}
    (left : WorkCursor a envL tickL m beginL pre nowL l)
    (right : WorkCursor b envR tickR n beginR pre nowR r)
    (pcL : l.pc = base + 78#64) (pcR : r.pc = base + 78#64)
    (same : SamePublic a b)
    (sigL : ReadArea (workScope s scopeL) l (signatureArea s))
    (sigR : ReadArea (workScope t scopeR) r (signatureArea t))
    (poolL : ReadArea (workScope s scopeL) l (poolRegion (Reduce.reduceBase base)))
    (poolR : ReadArea (workScope t scopeR) r (poolRegion (Reduce.reduceBase base)))
    (scalarL : fieldAt l (s.reg 12#5 + 32#64) = fieldAt s (s.reg 12#5 + 32#64))
    (scalarR : fieldAt r (t.reg 12#5 + 32#64) = fieldAt t (t.reg 12#5 + 32#64))
    (constL : ∀ i : Fin 17, l.mem.read64 ((poolRegion (Reduce.reduceBase base)).base +
      BitVec.ofNat 64 (8 * i.val)) = BitVec.ofNat 64 modulusWords[i.val]!)
    (constR : ∀ i : Fin 17, r.mem.read64 ((poolRegion (Reduce.reduceBase base)).base +
      BitVec.ofNat 64 (8 * i.val)) = BitVec.ofNat 64 modulusWords[i.val]!)
    (boardL : ScalarBoard nowL) (boardR : ScalarBoard nowR) :
    ∃ ev nextL nextR outL outR,
      WorkCursor a envL tickL m beginL (pre ++ ev) nextL outL ∧
      WorkCursor b envR tickR n beginR (pre ++ ev) nextR outR ∧
      outL.pc = base + (if ofLE (fieldAt s (s.reg 12#5 + 32#64)) < ScalarAdd.order then 152#64 else 416#64) ∧
      outR.pc = base + (if ofLE (fieldAt t (t.reg 12#5 + 32#64)) < ScalarAdd.order then 152#64 else 416#64) ∧
      outL.reg 28#5 = base + 0x1728#64 ∧ outR.reg 28#5 = base + 0x1728#64 ∧ ev.length ≤ 19 ∧
      (∀ p, (workScope s scopeL).protected p → outL.mem.read8 p = l.mem.read8 p) ∧
      (∀ p, (workScope t scopeR).protected p → outR.mem.read8 p = r.mem.read8 p) := by
  obtain ⟨gL, vL, cL, orderL⟩ := scalar_input a left.locals pcL sigL poolL constL
  obtain ⟨gR, vR, cR, orderR⟩ := scalar_input b right.locals pcR sigR poolR constR
  have even : base.toNat % 2 = 0 := by have := a.key.caller.aligned; omega
  obtain ⟨nextL, outL, runL, locL, platformL, tableL, exitL, cellsL, cost⟩ :=
    scalar_run left.wrapper a.holdsWorkText pcL even left.locals gL envL
      (tickL + pre.length) nowL boardL left.run.state
  obtain ⟨nextR, outR, runR, locR, platformR, tableR, exitR, cellsR, _⟩ :=
    scalar_run right.wrapper b.holdsWorkText pcR even right.locals gR envR
      (tickR + pre.length) nowR boardR right.run.state
  have sameField : fieldAt l (l.reg 18#5 + 32#64) = fieldAt r (r.reg 18#5 + 32#64) := by
    rw [left.locals.2.2.2.1, right.locals.2.2.2.1, scalarL, scalarR, same.scalar]
  have trace := scalar_trace_public pcL pcR
    (left.locals.2.2.2.1.trans (same.signature.trans right.locals.2.2.2.1.symm))
    (signatureWords_eq sameField) (fun i => (cL i).trans (cR i).symm)
  rw [← trace] at runR
  rw [vL, orderL, scalarL] at exitL
  rw [vR, orderR, scalarR] at exitR
  exact ⟨_, nextL, nextR, outL, outR, left.advance runL locL platformL, right.advance runR locR platformR,
    exitL, exitR, tableL, tableR, cost, cellsL, cellsR⟩

theorem WorkCursor.scalarResources {base scope s text}
    {a : EntryInput base scope s text} {env tick m begin now l pre}
    (left : WorkCursor a env tick m begin pre now l) :
    ReadArea (workScope s scope) l (signatureArea s) ∧
    ReadArea (workScope s scope) l (poolRegion (Reduce.reduceBase base)) ∧
    fieldAt l (s.reg 12#5 + 32#64) = fieldAt s (s.reg 12#5 + 32#64) ∧
    (∀ i : Fin 17, l.mem.read64 ((poolRegion (Reduce.reduceBase base)).base +
      BitVec.ofNat 64 (8 * i.val)) = BitVec.ofNat 64 modulusWords[i.val]!) := by
  have stack : (rootFrame s).Disjoint (poolRegion (Reduce.reduceBase base)) :=
    fun p h => a.key.caller.codeApart p ⟨h.1, a.linked.poolInside p h.2⟩
  have flag : (flagArea s).Disjoint (poolRegion (Reduce.reduceBase base)) :=
    fun p h => a.key.flagText p ⟨h.1, a.linked.poolInside p h.2⟩
  exact ⟨left.read a.signature a.signatureFrame a.signatureFlag, left.read a.linked.pool stack flag,
    left.keepsField a.signature a.signatureFrame a.signatureFlag 32 (by change 64 ≤ 64; decide),
    fun i => (left.keepsWord a.linked.pool stack flag (8 * i.val)
      (by change _ ≤ 136; have := i.isLt; omega)).trans (a.linked.poolWords i)⟩

end Crypto.Ed25519.Verify.RISCV64
