import Proofs.BlsG2Uncompress.X86HeaderPair

set_option maxRecDepth 22000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true
namespace Crypto.BlsG2Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64.Linked (LinkedReplay)

variable {fast : Bool} {base : Val} {ra rb : Authority} {a b s t : Cpu}

theorem HeaderState.access {n : Nat} (h : HeaderState fast base n a s)
    (read : ReturnAccess ra a) : ReturnAccess ra s := by
  constructor
  · rw [h.memory, h.registers]; exact read.target
  · rw [h.registers]; exact read.reads

theorem HeaderPair.store {n : Nat} (c : HeaderPair fast base ra rb a b)
    (ha : HeaderState fast base n a s) (hb : HeaderState fast base n b t) :
    StoreCursor fast base n s t := by
  refine ⟨ha.pointer, hb.pointer, ha.loaded, hb.loaded, ha.alive, hb.alive, ?_, ?_⟩
  · rw [ha.registers, hb.registers]; exact c.cursor.stack
  · rw [ha.registers, hb.registers]; exact c.cursor.output

theorem HeaderState.reject (h : HeaderState fast base 0x5c3 a s) (bad : reference (inputBytes a) = none)
    (result : ExitFacts false s t) : Rejected a t :=
  ⟨bad, result.status, result.memory.trans h.memory, by rw [result.stack, h.registers], result.live,
    by rw [← h.registers]; exact result.restored⟩

theorem HeaderPair.reject (c : HeaderPair fast base ra rb a b)
    (ha : HeaderState fast base 0x5c3 a s) (hb : HeaderState fast base 0x5c3 b t)
    (aa : ReturnAccess ra a) (ab : ReturnAccess rb b) (bad : reference (inputBytes a) = none) :
    ∃ ev, LinkedReplay (profileWrapperFamily fast base) ra s ev (execute (ReturnLane false) s) ∧
      LinkedReplay (profileWrapperFamily fast base) rb t ev (execute (ReturnLane false) t) ∧
      ev.length = 9 ∧ Rejected a (execute (ReturnLane false) s) ∧ Rejected b (execute (ReturnLane false) t) := by
  obtain ⟨ev, x, y, n, u, v⟩ := StoreCursor.finish false (c.store ha hb) c.ea c.eb (ha.access aa) (hb.access ab)
  exact ⟨ev, x, y, n, ha.reject bad u, hb.reject (by rw [← c.data]; exact bad) v⟩

private theorem head_eq (u : UInt8) : u = UInt8.ofBitVec u.toBitVec := by cases u; rfl

private theorem different : ∀ v : BitVec 8, v ≠ 0xc0#8 → UInt8.ofBitVec v ≠ 0xc0 := by decide +kernel

theorem HeaderPair.uncompressed (c : HeaderPair fast base ra rb a b)
    (aa : ReturnAccess ra a) (ab : ReturnAccess rb b) (bad : (headerByte a).getLsbD 7 = false) :
    ∃ sa sb ev, LinkedReplay (profileWrapperFamily fast base) ra a ev sa ∧
      LinkedReplay (profileWrapperFamily fast base) rb b ev sb ∧ ev.length = 11 ∧
      Rejected a sa ∧ Rejected b sb := by
  have plain : HeaderTest.compressed.conditionMet (headerByte a) = true := by rw [HeaderTest.conditionMet, bad]; rfl
  obtain ⟨_, pa, pb, n, ha, hb⟩ := c.test .compressed c.start.1 c.start.2 plain
  have ref : reference (inputBytes a) = none := by
    rw [dispatch_eq (inputBytes a) (headerByte a) (head_eq (inputBytes a)[0]), dispatch, bad]
    rfl
  obtain ⟨_, qa, qb, m, xa, xb⟩ := c.reject ha hb aa ab ref
  refine ⟨_, _, _, pa.append qa, pb.append qb, ?_, xa, xb⟩
  rw [List.length_append, n, m]

theorem HeaderPair.infinity_prefix (c : HeaderPair fast base ra rb a b)
    (compressed : (headerByte a).getLsbD 7 = true) (inf : (headerByte a).getLsbD 6 = true) :
    ∃ sa sb ev, LinkedReplay (profileWrapperFamily fast base) ra a ev sa ∧
      LinkedReplay (profileWrapperFamily fast base) rb b ev sb ∧ ev.length = 4 ∧
      HeaderState fast base 0x35 a sa ∧ HeaderState fast base 0x35 b sb := by
  have first : HeaderTest.compressed.conditionMet (headerByte a) = false := by rw [HeaderTest.conditionMet, compressed]; rfl
  have second : HeaderTest.infinity.conditionMet (headerByte a) = false := by rw [HeaderTest.conditionMet, inf]; rfl
  obtain ⟨_, pa, pb, n, ha, hb⟩ := c.test .compressed c.start.1 c.start.2 first
  obtain ⟨_, qa, qb, m, xa, xb⟩ := c.test .infinity ha hb second
  refine ⟨_, _, _, pa.append qa, pb.append qb, ?_, xa, xb⟩
  rw [List.length_append, n, m]

theorem HeaderPair.bad_infinity (c : HeaderPair fast base ra rb a b)
    (aa : ReturnAccess ra a) (ab : ReturnAccess rb b)
    (compressed : (headerByte a).getLsbD 7 = true) (inf : (headerByte a).getLsbD 6 = true)
    (bad : headerByte a ≠ 0xc0#8) :
    ∃ sa sb ev, LinkedReplay (profileWrapperFamily fast base) ra a ev sa ∧
      LinkedReplay (profileWrapperFamily fast base) rb b ev sb ∧ ev.length = 15 ∧
      Rejected a sa ∧ Rejected b sb := by
  have last : HeaderTest.infinityHeader.conditionMet (headerByte a) = true := by
    simp [HeaderTest.conditionMet, bad]
  obtain ⟨_, _, _, pa, pb, n, ha, hb⟩ := c.infinity_prefix compressed inf
  obtain ⟨_, qa, qb, m, xa, xb⟩ := c.test .infinityHeader ha hb last
  have ref : reference (inputBytes a) = none := by
    have ne : UInt8.ofBitVec (headerByte a) ≠ 0xc0 := different _ bad
    rw [dispatch_eq (inputBytes a) (headerByte a) (head_eq (inputBytes a)[0]), dispatch, if_pos compressed, if_pos inf, if_neg (fun h => ne h.1)]
  obtain ⟨_, ea, eb, k, za, zb⟩ := c.reject xa xb aa ab ref
  refine ⟨_, _, _, (pa.append qa).append ea, (pb.append qb).append eb, ?_, za, zb⟩
  rw [List.length_append, List.length_append, n, m, k]

theorem HeaderPair.ordinary (c : HeaderPair fast base ra rb a b)
    (compressed : (headerByte a).getLsbD 7 = true) (ordinary : (headerByte a).getLsbD 6 = false) :
    ∃ sa sb ev, LinkedReplay (profileWrapperFamily fast base) ra a ev sa ∧
      LinkedReplay (profileWrapperFamily fast base) rb b ev sb ∧ ev.length = 4 ∧
      HeaderState fast base 0x1b6 a sa ∧ HeaderState fast base 0x1b6 b sb := by
  have first : HeaderTest.compressed.conditionMet (headerByte a) = false := by rw [HeaderTest.conditionMet, compressed]; rfl
  have second : HeaderTest.infinity.conditionMet (headerByte a) = true := by rw [HeaderTest.conditionMet, ordinary]; rfl
  obtain ⟨_, pa, pb, n, ha, hb⟩ := c.test .compressed c.start.1 c.start.2 first
  obtain ⟨_, qa, qb, m, xa, xb⟩ := c.test .infinity ha hb second
  refine ⟨_, _, _, pa.append qa, pb.append qb, ?_, xa, xb⟩
  rw [List.length_append, n, m]

#print axioms HeaderState.access
#print axioms HeaderPair.store
#print axioms HeaderState.reject
#print axioms HeaderPair.reject
#print axioms HeaderPair.uncompressed
#print axioms HeaderPair.infinity_prefix
#print axioms HeaderPair.bad_infinity
#print axioms HeaderPair.ordinary

end Crypto.BlsG2Uncompress.X86_64
