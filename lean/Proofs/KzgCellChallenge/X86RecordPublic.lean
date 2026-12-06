import Proofs.KzgCellChallenge.X86RecordEvents

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace Crypto.Kzg.CellChallenge.X86_64

open X86
open Crypto.X86_64 (Event)
open Crypto.HMACSHA256.X86_64 (copyEvents)

private theorem paired_index {image : Image} {base : Val} {a b : Invocation image base}
    (same : SamePublic a b) {s t : Cpu} {i : Fin a.args.entries.size} {j : Fin b.args.entries.size}
    (row : i.val = j.val) (cell : Bool) (pc : s.rip = t.rip) (left : RecordArgs a i s)
    (right : RecordArgs b j t) : eventsFor (writeIndex cell) s = eventsFor (writeIndex cell) t := by
  have req := left.request.trans (same.request.trans right.request.symm)
  have idx := left.index.trans ((congrArg (BitVec.ofNat 64) row).trans right.index.symm)
  have tabA := (index_loaded left.view left.request i left.index cell).1
  have tabB := (index_loaded right.view right.request j right.index cell).1
  have region : (indexRegion a.request cell).base = (indexRegion b.request cell).base := by
    cases cell
    · exact same.commitmentIndices
    · exact same.cellIndices
  have cursor : s.regs.get .rdi = t.regs.get .rdi := by
    rw [left.dest, right.dest, recordDest, recordDest, recordOffset, recordOffset, same.work, same.commitments, row]
  exact index_events_public cell pc req idx (tabA.trans (region.trans tabB.symm)) cursor left.live right.live

private theorem paired_payload {image : Image} {base : Val} {a b : Invocation image base}
    (same : SamePublic a b) {s t : Cpu} {i : Fin a.args.entries.size} {j : Fin b.args.entries.size}
    (row : i.val = j.val) (proof : Bool) (va : View a s.mem) (vb : View b t.mem)
    (reqA : s.regs.get .rbp = a.request.base) (reqB : t.regs.get .rbp = b.request.base)
    (idxA : s.regs.get .r15 = BitVec.ofNat 64 i.val) (idxB : t.regs.get .r15 = BitVec.ofNat 64 j.val)
    (destA : s.regs.get .rdi = a.cpu.regs.get .rdx + BitVec.ofNat 64 (recordOffset a.args i.val +
      if proof then 2064 else 0))
    (destB : t.regs.get .rdi = b.cpu.regs.get .rdx + BitVec.ofNat 64 (recordOffset b.args j.val +
      if proof then 2064 else 0))
    (pcA : s.rip = base + (if proof then 238#64 else 216#64))
    (pcB : t.rip = base + (if proof then 238#64 else 216#64))
    (la : s.ms = none) (lb : t.ms = none) (dfa : s.flags.df = false) (dfb : t.flags.df = false) :
    payloadEvents proof s = payloadEvents proof t := by
  have readyA := payload_entry va reqA i idxA proof destA pcA la dfa
  have readyB := payload_entry vb reqB j idxB proof destB pcB lb dfb
  have region : (payloadRegion a.request proof).base = (payloadRegion b.request proof).base := by
    cases proof
    · exact same.cells
    · exact same.proofs
  have src : (payloadStart proof s).regs.get .rsi = (payloadStart proof t).regs.get .rsi := by
    rw [readyA.2.1, readyB.2.1, region, row]
  have dst : (payloadStart proof s).regs.get .rdi = (payloadStart proof t).regs.get .rdi := by
    rw [readyA.2.2.1, readyB.2.2.1, same.work, payloadOffset, payloadOffset, recordOffset, recordOffset,
      same.commitments, row]
  have pc := readyA.1.trans readyB.1.symm
  have setup := payload_setup_public proof (pcA.trans pcB.symm) (reqA.trans (same.request.trans reqB.symm)) la lb
  unfold payloadEvents
  dsimp only
  rw [setup, pc, src, dst]

theorem record_round_public {image : Image} {base : Val} {a b : Invocation image base}
    (same : SamePublic a b) {i : Nat} {s t u v : Cpu} {xs ys : List Event}
    (left : RecordLoop a i s) (right : RecordLoop b i t)
    (p : RecordTrace a i s u xs) (q : RecordTrace b i t v ys) : xs = ys := by
  obtain ⟨sa, ca, ai, ia, ba, da, au, shapeA⟩ := p.body
  obtain ⟨sb, cb, bi, ib, bb, db, bu, shapeB⟩ := q.body
  have agree : ai.val = bi.val := ia.trans ib.symm
  have atA : i < a.args.entries.size := ia ▸ ai.isLt
  have atB : i < b.args.entries.size := ib ▸ bi.isLt
  let x := recordGuard s
  let y := recordGuard t
  have ga := record_guard left (Nat.le_of_lt atA)
  have gb := record_guard right (Nat.le_of_lt atB)
  have inA : x.rip = base + 187#64 := by rw [show x.rip = _ from ga.1, if_neg (by omega)]
  have inB : y.rip = base + 187#64 := by rw [show y.rip = _ from gb.1, if_neg (by omega)]
  have lx : RecordArgs a ai x := ⟨ga.2.2.1.symm ▸ left.view,
    (congrArg (fun bank => bank.get .rbp) ga.2.1).trans left.request,
    (congrArg (fun bank => bank.get .r15) ga.2.1).trans (left.index.trans (congrArg (BitVec.ofNat 64) ia.symm)),
    (congrArg (fun bank => bank.get .rdi) ga.2.1).trans (left.dest.trans (congrArg (recordDest a) ia.symm)),
    ga.2.2.2.1, ga.2.2.2.2⟩
  have ry : RecordArgs b bi y := ⟨gb.2.2.1.symm ▸ right.view,
    (congrArg (fun bank => bank.get .rbp) gb.2.1).trans right.request,
    (congrArg (fun bank => bank.get .r15) gb.2.1).trans (right.index.trans (congrArg (BitVec.ofNat 64) ib.symm)),
    (congrArg (fun bank => bank.get .rdi) gb.2.1).trans (right.dest.trans (congrArg (recordDest b) ib.symm)),
    gb.2.2.2.1, gb.2.2.2.2⟩
  have ax := index_written lx.view lx.request ai lx.index false lx.dest
  have by' := index_written ry.view ry.request bi ry.index false ry.dest
  have lx₁ := index_state lx false ax.view
  have ry₁ := index_state ry false by'.view
  have ax₂ := index_written lx₁.view lx₁.request ai lx₁.index true lx₁.dest
  have by₂ := index_written ry₁.view ry₁.request bi ry₁.index true ry₁.dest
  have lx₂ := index_state lx₁ true ax₂.view
  have ry₂ := index_state ry₁ true by₂.view
  have first := paired_index same agree false (inA.trans inB.symm) lx ry
  have pcX : (indexState false x).rip = base + 201#64 := by
    change x.rip + 14#64 = _
    rw [inA, BitVec.add_assoc]; rfl
  have pcY : (indexState false y).rip = base + 201#64 := by
    change y.rip + 14#64 = _
    rw [inB, BitVec.add_assoc]; rfl
  have second := paired_index same agree true (pcX.trans pcY.symm) lx₁ ry₁
  have px₂ : (afterIndices x).rip = base + 216#64 := by
    change (indexState false x).rip + 15#64 = _
    rw [pcX, BitVec.add_assoc]; rfl
  have py₂ : (afterIndices y).rip = base + 216#64 := by
    change (indexState false y).rip + 15#64 = _
    rw [pcY, BitVec.add_assoc]; rfl
  have payload := paired_payload same agree false lx₂.view ry₂.view lx₂.request ry₂.request lx₂.index ry₂.index
    lx₂.dest ry₂.dest px₂ py₂ lx₂.live ry₂.live lx₂.df ry₂.df
  have aq := (da.reg .rbp (by decide) (by decide) (by decide)).trans lx₂.request
  have bq := (db.reg .rbp (by decide) (by decide) (by decide)).trans ry₂.request
  have aidx := (da.reg .r15 (by decide) (by decide) (by decide)).trans lx₂.index
  have bidx := (db.reg .r15 (by decide) (by decide) (by decide)).trans ry₂.index
  have proof := paired_payload same agree true da.view db.view aq bq aidx bidx da.dest db.dest da.pc db.pc
    da.live db.live da.df db.df
  have head := guard_events_public .records (left.pc.trans right.pc.symm) left.live right.live
  have tail := latch_events_public .records (ba.pc.trans bb.pc.symm) ba.live bb.live
  rw [shapeA, shapeB, head, tail]
  have body : recordBodyEvents x ca = recordBodyEvents y cb := by
    unfold recordBodyEvents
    have begins : payloadEvents false (afterIndices x) = payloadEvents false (afterIndices y) := payload
    rw [first, second, begins, proof]
  exact congrArg (fun z => (eventsFor Loop.records.guard t ++ z) ++ eventsFor Loop.records.tailOps sb) body

end Crypto.Kzg.CellChallenge.X86_64
