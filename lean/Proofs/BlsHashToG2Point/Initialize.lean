import Proofs.BlsHashToG2Point.Layout
import Proofs.BlsXmd.ARMRange

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3700000

namespace Crypto.BlsHashToG2Point
open EthLib.Cryptography.Bls (Fp2 G1 G2)
open EthLib.Cryptography.Bls.HashToCurve
open Crypto.BlsFp6Mul (fromFp2 toFp2)

open Crypto.Baseline (Address Region)
open Crypto.BlsXmd.ARM64 (Writes Same addr)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word)

structure Input (l : Layout) (data : ByteArray) where
  region : Region
  size : Nat
  offset : Nat
  layout : Crypto.Reference.ByteList.WellFormed ⟨size,offset,data⟩
  extent : size ≤ region.bytes
  valid : region.Valid
  separate : region.Disjoint l.work

variable {l : Layout} {data : ByteArray} {m n : Arm64.Memory}

def Input.value (x : Input l data) : Crypto.Reference.ByteList := ⟨x.size,x.offset,data⟩

def Input.Encoded (x : Input l data) (m : Arm64.Memory) :=
  EncodedByteList m x.region.base x.value

theorem Input.keep (x : Input l data) (h : x.Encoded m) (eq : Same m n x.region) :
    x.Encoded n :=
  EncodedByteList.preserved h x.layout x.extent x.valid eq

def sizes (m : Arm64.Memory) (w : Address) := (m.write64 w 256).write64 (w+8) 280

def writeHeader (m : Arm64.Memory) (w a b : Address) :=
  let t := sizes m w
  t.write64 (w+1704) (t.read64 (a+16#64) + t.read64 (b+16#64) + 696)

def Layout.initialized (l : Layout) (m : Arm64.Memory) :=
  (sizes m l.work.base).write64 (l.work.base+1704) (BitVec.ofNat 64 (696+l.msg.size+l.dst.size))

theorem sizes_writes (m : Arm64.Memory) (w : Address) :
    Writes m (sizes m w) w 16 :=
  (Writes.word m w 256).join (Writes.word _ _ 280)

theorem sizes_keep (h : l.Valid) {r : Region} (sep : r.Disjoint l.work) :
    Same m (sizes m l.work.base) r := by
  have room := h.capacity
  apply Writes.apart (i := 0) (n := 16) _ h.work (by omega) sep
  simpa [addr] using sizes_writes m l.work.base

theorem initialize_eq (h : l.Valid) {a : Input l l.msg} {b : Input l l.dst}
    (message : a.Encoded m) (domain : b.Encoded m) :
    writeHeader m l.work.base a.region.base b.region.base = l.initialized m := by
  have msg := a.keep message (sizes_keep h a.separate)
  have dst := b.keep domain (sizes_keep h b.separate)
  unfold Input.Encoded at msg dst
  simp only [writeHeader,Layout.initialized,msg.count,dst.count,Input.value,BitVec.ofNat_add]
  congr 1
  bv_omega

theorem Layout.Valid.initialize_frame (h : l.Valid) {r : Region} (sep : r.Disjoint l.work) :
    Same m (l.initialized m) r := by
  have room := h.capacity
  apply (sizes_keep h sep).trans
  exact Writes.apart (i := 1704) (n := 8) (Writes.word _ _ _) h.work (by omega) sep

private def pairWords (i : Nat) : Address := if i = 0 then 256 else 280

theorem sizes_read (m : Arm64.Memory) (w : Address) :
    (sizes m w).read64 w = 256 ∧ (sizes m w).read64 (w+8) = 280 := by
  have e : sizes m w = writeWords m w pairWords 2 := by simp [sizes,writeWords,pairWords]
  rw [e]
  constructor
  · simpa [pairWords] using writeWords_word m w pairWords 2 0 (by decide) (by decide)
  · exact writeWords_word m w pairWords 2 1 (by decide) (by decide)

theorem initialized_read (l : Layout) (m : Arm64.Memory) :
    (l.initialized m).read64 l.work.base = 256 ∧
    (l.initialized m).read64 (l.work.base+8) = 280 ∧
    (l.initialized m).read64 (l.work.base+1704) = BitVec.ofNat 64 (696+l.msg.size+l.dst.size) := by
  let t := sizes m l.work.base
  have w : Writes t (l.initialized m) (addr l.work.base 1704) 8 := Writes.word _ _ _
  have lo := w.word_away (k := 0) (by decide) (by decide) (by decide)
  have hi := w.word_away (k := 8) (by decide) (by decide) (by decide)
  simp only [addr,BitVec.add_zero] at lo hi
  change _ ∧ (l.initialized m).read64 (l.work.base+8#64) = _ ∧ _
  rw [lo,hi]
  refine ⟨(sizes_read _ _).1,(sizes_read _ _).2,?_⟩
  simpa [writeWords,Layout.initialized,t] using
    writeWords_word t (l.work.base+1704) (fun _ => BitVec.ofNat 64 (696+l.msg.size+l.dst.size)) 1 0
      (by decide) (by decide)

#print axioms Input.keep
#print axioms sizes_writes
#print axioms sizes_keep
#print axioms initialize_eq
#print axioms Layout.Valid.initialize_frame
#print axioms sizes_read
#print axioms initialized_read

end Crypto.BlsHashToG2Point
