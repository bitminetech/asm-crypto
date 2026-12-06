import Proofs.KzgCellChallenge.RISCVCommitPublic

set_option maxRecDepth 8192
set_option maxHeartbeats 2600000

namespace Crypto.Kzg.CellChallenge.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access reg_zero)
open Crypto.Poly1305.RISCV64 (Op publicPath observations execute)

private theorem index_access_public {s t : CPU} (cell : Bool) (pc : s.pc = t.pc)
    (req : s.reg 18#5 = t.reg 18#5) (i : s.reg 23#5 = t.reg 23#5)
    (sx : cell = true → s.reg 7#5 = s.reg 23#5 <<< 3)
    (tx : cell = true → t.reg 7#5 = t.reg 23#5 <<< 3)
    (pointer : requestAddress s (if cell then 32#64 else 24#64) =
      requestAddress t (if cell then 32#64 else 24#64)) :
    observations (indexArgs cell) s = observations (indexArgs cell) t := by
  let n := if cell then 1 else 2
  let start := (indexArgs cell).take n
  let rest := (indexArgs cell).drop n
  have exact : indexArgs cell = start ++ rest := by cases cell <;> rfl
  have one : (publicPath start [18#5,23#5]).isSome = true := by cases cell <;> decide +kernel
  have two : (publicPath rest [6#5,7#5]).isSome = true := by cases cell <;> decide +kernel
  have first := public_observations one pc (by
    intro r has
    simp only [List.mem_cons, List.not_mem_nil, or_false] at has
    rcases has with rfl | rfl
    · exact req
    · exact i)
  have after (s : CPU) (valid : cell = true → s.reg 7#5 = s.reg 23#5 <<< 3) :
      let u := execute start s
      u.pc = s.pc + (if cell then 4#64 else 8#64) ∧
        u.reg 6#5 = requestAddress s (if cell then 32#64 else 24#64) ∧
        u.reg 7#5 = s.reg 23#5 <<< 3 := by
    cases cell <;>
      simp (config := {decide := true}) [start, n, indexArgs, requestAddress,
        scalar, liftInstruction, execute, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
        Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
        Crypto.RISCV64.Width.load, Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance,
        Crypto.RISCV64.reg_write, valid, BitVec.add_assoc]
  have ss := after s sx
  have tt := after t tx
  have pcOut : (execute start s).pc = (execute start t).pc := by rw [ss.1, tt.1, pc]
  have reg6 := ss.2.1.trans (pointer.trans tt.2.1.symm)
  have reg7 : (execute start s).reg 7#5 = (execute start t).reg 7#5 := by rw [ss.2.2, tt.2.2, i]
  have second := public_observations two pcOut (by
    intro r has
    simp only [List.mem_cons, List.not_mem_nil, or_false] at has
    rcases has with rfl | rfl
    · exact reg6
    · exact reg7)
  rw [exact, observed_append, observed_append, first, second]

theorem index_phase_public {image : Image} {base : Addr} {a b : Invocation image base}
    (same : SamePublic a b) {s t : CPU}
    (i : Fin a.args.entries.size) (j : Fin b.args.entries.size) (agrees : i.val = j.val)
    (left : RecordArgs a i s) (right : RecordArgs b j t) (cell : Bool) (pc : s.pc = t.pc)
    (scaledA : cell = true → s.reg 7#5 = s.reg 23#5 <<< 3)
    (scaledB : cell = true → t.reg 7#5 = t.reg 23#5 <<< 3) :
    observations (indexArgs cell ++ endianCode (indexSite cell)) s =
      observations (indexArgs cell ++ endianCode (indexSite cell)) t := by
  have argsA := index_arguments s cell scaledA
  have argsB := index_arguments t cell scaledB
  have requestWord (c : Invocation image base) (u : CPU) (view : MemoryView c u.mem)
      (address : u.reg 18#5 = c.request.base) :
      requestAddress u (if cell then 32#64 else 24#64) = (arrayRegion c.request cell).base := by
    rw [requestAddress, address]
    cases cell
    · exact view.requestWord 3
    · exact view.requestWord 4
  have pointer := (requestWord a s left.view left.request).trans
    ((common_index_array same cell).trans (requestWord b t right.view right.request).symm)
  have ix : s.reg 23#5 = t.reg 23#5 := by rw [left.index, right.index, agrees]
  have req := left.request.trans (same.request.trans right.request.symm)
  have whereCopy : (execute (indexArgs cell) s).pc = (execute (indexArgs cell) t).pc := by rw [argsA.1, argsB.1, pc]
  have target : s.reg 22#5 = t.reg 22#5 := by rw [left.dest, right.dest, agrees, common_record same]
  have endAt : (execute (indexArgs cell) s).reg (indexSite cell).dest =
      (execute (indexArgs cell) t).reg (indexSite cell).dest := by
    cases cell <;> exact argsA.2.2.2.1.trans (target.trans argsB.2.2.2.1.symm)
  rw [observed_append, observed_append, index_access_public cell pc req ix scaledA scaledB pointer,
    write_public _ whereCopy endAt]

theorem payload_args_public {s t : CPU} (proof : Bool) (pc : s.pc = t.pc)
    (req : s.reg 18#5 = t.reg 18#5) : observations (payloadArgs proof) s = observations (payloadArgs proof) t := by
  have cert : (publicPath (payloadArgs proof) [18#5]).isSome = true := by cases proof <;> decide +kernel
  exact public_observations cert pc (fun r seen => by obtain rfl := List.mem_singleton.mp seen; exact req)

theorem payload_copy_public {image : Image} {base : Addr} {a b : Invocation image base}
    (same : SamePublic a b) {s t : CPU} (i : Fin a.args.entries.size) (j : Fin b.args.entries.size)
    (agrees : i.val = j.val) (proof : Bool)
    (viewA : MemoryView a s.mem) (viewB : MemoryView b t.mem)
    (reqA : s.reg 18#5 = a.request.base) (reqB : t.reg 18#5 = b.request.base)
    (idxA : s.reg 23#5 = BitVec.ofNat 64 i.val) (idxB : t.reg 23#5 = BitVec.ofNat 64 j.val)
    (dstA : s.reg 22#5 = a.cpu.reg 12#5 + BitVec.ofNat 64 (recordOffset a.args i.val + if proof then 2064 else 0))
    (dstB : t.reg 22#5 = b.cpu.reg 12#5 + BitVec.ofNat 64 (recordOffset b.args j.val + if proof then 2064 else 0))
    (pc : s.pc = t.pc) :
    observations (payloadArgs proof ++ copyRounds (payloadWords proof)) s =
      observations (payloadArgs proof ++ copyRounds (payloadWords proof)) t := by
  let u := payloadStart proof s
  let v := payloadStart proof t
  have left := payload_ready viewA reqA i idxA proof dstA
  have right := payload_ready viewB reqB j idxB proof dstB
  have viewU : MemoryView a u.mem := left.2.2.2.2.symm ▸ viewA
  have viewV : MemoryView b v.mem := right.2.2.2.2.symm ▸ viewB
  have copyA := payload_effect viewU i proof left.2.1 left.2.2.1 left.2.2.2.1
  have copyB := payload_effect viewV j proof right.2.1 right.2.2.1 right.2.2.2.1
  have source : u.reg 14#5 = v.reg 14#5 := by
    rw [show u.reg 14#5 = _ from left.2.1, show v.reg 14#5 = _ from right.2.1, common_payload same, agrees]
  have dest : u.reg 22#5 = v.reg 22#5 := by
    rw [show u.reg 22#5 = _ from left.2.2.1, show v.reg 22#5 = _ from right.2.2.1, same.work,
      recordOffset, recordOffset, same.commitments, agrees]
  have copyPC : u.pc = v.pc := by
    cases proof
    · change (execute cellArgs s).pc = (execute cellArgs t).pc
      rw [(cell_arguments s).1, (cell_arguments t).1, pc]
    · change (execute proofArgs s).pc = (execute proofArgs t).pc
      rw [(proof_arguments s).1, (proof_arguments t).1, pc]
  have copied := copy_public (payloadWords proof) (payloadWords proof) (by cases proof <;> decide)
    (by cases proof <;> decide) (Nat.le_refl _) copyA.grants copyB.grants copyPC source dest copyA.count copyB.count
  rw [observed_append, observed_append, payload_args_public proof pc (reqA.trans (same.request.trans reqB.symm))]
  exact congrArg (_ ++ ·) copied

theorem record_body_public {image : Image} {base : Addr} {a b : Invocation image base}
    (same : SamePublic a b) {s t : CPU} (i : Fin a.args.entries.size) (j : Fin b.args.entries.size)
    (agrees : i.val = j.val)
    (left : RecordArgs a i s) (right : RecordArgs b j t)
    (bodyA : RecordBodyResult a i s) (bodyB : RecordBodyResult b j t)
    (pc : s.pc = t.pc) :
    observations recordBodyOps s = observations recordBodyOps t := by
  let u := indexPhase false s
  let v := indexPhase false t
  let x := bothIndices s
  let y := bothIndices t
  have iA := index_phase left false (fun h => Bool.noConfusion h)
  have iB := index_phase right false (fun h => Bool.noConfusion h)
  have ai := index_phase iA.next true (fun _ => iA.scaled)
  have bi := index_phase iB.next true (fun _ => iB.scaled)
  have pcFirst : u.pc = v.pc := by
    rw [show u.pc = s.pc + 78#64 from iA.length, show v.pc = t.pc + 78#64 from iB.length, pc]
  have pcBoth : x.pc = y.pc := by
    rw [show x.pc = u.pc + 74#64 from ai.length, show y.pc = v.pc + 74#64 from bi.length, pcFirst]
  have first := index_phase_public same i j agrees left right false pc
    (fun h => Bool.noConfusion h) (fun h => Bool.noConfusion h)
  have second := index_phase_public same i j agrees iA.next iB.next true pcFirst (fun _ => iA.scaled) (fun _ => iB.scaled)
  have payload := payload_copy_public same i j agrees false ai.next.view bi.next.view
    ai.next.request bi.next.request ai.next.index bi.next.index ai.next.dest bi.next.dest pcBoth
  have last := payload_copy_public same i j agrees true bodyA.payloadView bodyB.payloadView
    bodyA.payloadRequest bodyB.payloadRequest bodyA.payloadIndex bodyB.payloadIndex
    bodyA.payloadCursor bodyB.payloadCursor (bodyA.payloadPC.trans bodyB.payloadPC.symm)
  have indexed (cell : Bool) (s : CPU) :
      execute (indexArgs cell ++ endianCode (indexSite cell)) s = indexPhase cell s := by
    rw [Crypto.Poly1305.RISCV64.execute_append, endian_effect]
    rfl
  have copied (proof : Bool) (s : CPU) :
      execute (payloadArgs proof ++ copyRounds (payloadWords proof)) s = payloadFinished proof s := by
    rw [Crypto.Poly1305.RISCV64.execute_append, copy_rounds_exec]
    rfl
  have wiring : recordBodyOps =
      (indexArgs false ++ endianCode (indexSite false)) ++
        ((indexArgs true ++ endianCode (indexSite true)) ++
        ((payloadArgs false ++ copyRounds (payloadWords false)) ++
        (payloadArgs true ++ copyRounds (payloadWords true)))) := by
    simp only [recordBodyOps, List.append_assoc]
  have join {start finish : List Op} {p q u v : CPU}
      (front : observations start p = observations start q)
      (left : execute start p = u) (right : execute start q = v)
      (back : observations finish u = observations finish v) :
      observations (start ++ finish) p = observations (start ++ finish) q := by
    simp only [observed_append, front, left, right, back]
  rw [wiring]
  exact join first (indexed false s) (indexed false t)
    (join second (indexed true u) (indexed true v)
      (join payload (copied false x) (copied false y) last))

end Crypto.Kzg.CellChallenge.RISCV64
