import Proofs.Secp256k1PublicKey.X86PublicSerialize
import Proofs.Secp256k1Decompress.X86Front

namespace Crypto.Secp256k1.Decompress.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8800000

open Crypto.X86_64.Linked (LinkedReplay)
open EthLib.Base.ByteOrder (toBE)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (loadWord load_word_effect)

open Crypto.Secp256k1.PublicKey.X86_64 (coordinateOutput coordinate_output_public)

theorem same_trace (xs : List Instr) (s : Cpu) :
    parentTrace xs s = PublicKey.X86_64.parentTrace xs s := by
  induction xs generalizing s with
  | nil => rfl
  | cons i tail ih =>
    rw [parentTrace, PublicKey.X86_64.parentTrace, ih]
    rfl

theorem coordinate_source_public (off len : Nat) {s t : Cpu} (pc : s.rip = t.rip)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (liveS : s.ms = none) (liveT : t.ms = none) :
    parentTrace (coordinateSource off len) s = parentTrace (coordinateSource off len) t := by
  simp [coordinateSource, parentTrace, observes, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
    Crypto.X86_64.operandAccess, load_word_effect, liveS, liveT,
    loadWord, fromReg, Ea.addr, Ea.offset, Regs.get_set_ne, BitVec.add_assoc, pc, sp]
  simp [step, Cpu.stopped, liveS, liveT, Op.lockIllegal, wellFormed2, Operand.isMem,
    Operand.locked, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg,
    Cpu.setRip, Regs.get_set_ne, BitVec.add_assoc, pc, sp]


theorem store_public {base : BitVec 64} {s t u v : Cpu} (same : SamePublic s t) (y : Bool)
    (x : Positioned base s u (atStore y)) (z : Positioned base t v (atStore y))
    (a : Stored base s u (store y u) y) (b : Stored base t v (store y v) y) :
    storeTrace y u = storeTrace y v := by
  have pc := x.pc.trans z.pc.symm
  have sp := x.stack.trans (same.local_eq.trans z.stack.symm)
  have dst := x.destination.trans (same.output.trans z.destination.symm)

  let len := if y then 8 else 5
  have l := coordinate_loaded u (sourceOff y) len x.live
  have r := coordinate_loaded v (sourceOff y) len z.live
  have next := coordinate_output_public (destOff y)
    (s := execute (coordinateSource (sourceOff y) len) u)
    (t := execute (coordinateSource (sourceOff y) len) v)
    (by rw [l.pc,r.pc,pc]) (by rw [l.output,r.output,dst]) (l.live.trans x.live) (r.live.trans z.live)
  unfold storeTrace storeCode emitCoordinate
  rw [trace_append,trace_append,coordinate_source_public _ _ pc sp x.live z.live,
    same_trace (coordinateOutput _),same_trace (coordinateOutput _) (execute _ v)]
  rw [next]

theorem end_public {base : BitVec 64} {s t u v : Cpu} (same : SamePublic s t)
    (x : Positioned base s u (pastStore true)) (z : Positioned base t v (pastStore true)) :
    endTrace u = endTrace v := by
  have pc := x.pc.trans z.pc.symm

  simp only [endTrace,endCode,parentTrace,pc]
  rfl

theorem serialize_public {base : BitVec 64} {a b : Authority} {s t : Cpu}
    (left : Invocation base a s) (right : Invocation base b t) (same : SamePublic s t)
    {u v : Cpu} {p q} {x y : Nat × Nat}
    (first : LinkedReplay (family base) a s p u) (second : LinkedReplay (family base) b t q v)
    (r : Converted base s u x) (d : Converted base t v y) :
    serializeTrace u = serializeTrace v := by
  have l : Positioned base s u (atStore false) := ⟨r.pc,r.stack,r.destination,r.live⟩
  have m : Positioned base t v (atStore false) := ⟨d.pc,d.stack,d.destination,d.live⟩
  obtain ⟨a,b⟩ := left.write_path first false l
  obtain ⟨e,f⟩ := right.write_path second false m
  have g := (left.write_path (first.append a) true b.pos).2
  have h := (right.write_path (second.append e) true f.pos).2
  unfold serializeTrace
  rw [store_public same false l m b f,store_public same true b.pos f.pos g h,end_public same g.pos h.pos]

end Crypto.Secp256k1.Decompress.X86_64
