import Proofs.BlsHashToG2Point.XmdSpace
import Proofs.BlsHashToG2Point.Fields

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 570000

namespace Crypto.BlsHashToG2Point
open EthLib.Cryptography.Bls (Fp2 G1 G2)
open EthLib.Cryptography.Bls.HashToCurve
open Crypto.BlsFp6Mul (fromFp2 toFp2)

open Crypto.Baseline (Address Region)
open Crypto.BlsXmd.ARM64 (Same Holds addr)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

variable {l : Layout} {a : Input l l.msg} {b : Input l l.dst} {m n : Arm64.Memory}

structure Packet (l : Layout) (a : Input l l.msg) (b : Input l l.dst) (m : Arm64.Memory) : Prop where
  message : a.Encoded m
  domain : b.Encoded m
  length : m.read64 l.work.base = 256#64
  capacity : m.read64 (l.addr .buffer) = 280#64
  scratch : m.read64 (l.addr .xmd) = BitVec.ofNat 64 (l.area .xmd).bytes

theorem Packet.prepare (v : l.Valid) (msg : a.Encoded m) (dst : b.Encoded m) :
    Packet l a b (writeHeader m l.work.base a.region.base b.region.base) := by
  rw [initialize_eq v msg dst]
  obtain ⟨len,cap,tmp⟩ := initialized_read l m
  exact ⟨a.keep msg (v.initialize_frame a.separate),b.keep dst (v.initialize_frame b.separate),len,cap,tmp⟩

theorem Packet.keep (h : Packet l a b m) (va : Same m n a.region) (vb : Same m n b.region)
    (v : l.Valid) (eq : Same m n l.work) : Packet l a b n := by
  have size := v.capacity
  have len := eq.word v.work 0 (by omega)
  simp only [addr,BitVec.add_zero] at len
  have cap := eq.word v.work 8 (by omega)
  have tmp := eq.word v.work 1704 (by omega)
  exact ⟨a.keep h.message va,b.keep h.domain vb,len.trans h.length,cap.trans h.capacity,tmp.trans h.scratch⟩

theorem Packet.sizes (h : Packet l a b m) (v : l.Valid) :
    (m.read64 (l.addr .xmd)).toNat = (l.area .xmd).bytes ∧
    (m.read64 (l.addr .buffer)).toNat = (l.area .buffer).bytes := by
  have room := v.capacity
  have bound : l.work.base.toNat + l.work.bytes ≤ 2^64 := v.work
  rw [h.scratch,h.capacity,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by
    change 696+l.msg.size+l.dst.size < 2^64
    omega)]
  exact ⟨rfl,rfl⟩

theorem Layout.length_base (l : Layout) : l.addr .length = l.work.base := by
  change l.work.base + 0#64 = _
  exact BitVec.add_zero _

theorem Layout.length_area (l : Layout) : l.area .length = ⟨l.work.base,8⟩ := by
  change (⟨l.addr .length,8⟩ : Region) = _
  rw [l.length_base]

theorem Fields.output {size : Nat}
    (result : EncodedByteList m (l.addr .buffer) (BlsXmd.outputList size l.msg l.dst 256)) :
    Fields l m 0 :=
  Fields.start (l := l) (m := m) (v := BlsXmd.outputList size l.msg l.dst 256) rfl
    (BlsXmd.ethlib l.msg l.dst 256 (by decide)) result

theorem Fields.packet {v : Crypto.Reference.ByteList}
    (start : v.offset = 24) (ref : BlsXmd.reference l.msg l.dst 256 = .ok v.bytes)
    (out : EncodedByteList m (l.addr .buffer) v)
    (valid : l.Valid) (eq : Same m n (l.area .buffer)) : Fields l n 0 := by
  have h := xmd_bytes v start ref out
  have after := eq.bytes (valid.area _) h (by
    change 24 + (uniform l.msg l.dst).size ≤ 280
    rw [uniform_size])
  change Holds n (addr (addr l.work.base 8) 24) _ at after
  rw [BlsXmd.ARM64.addr_add] at after
  exact ⟨after,fun _ p => False.elim (Nat.not_lt_zero _ p)⟩

#print axioms Packet.prepare
#print axioms Packet.keep
#print axioms Packet.sizes
#print axioms Layout.length_base
#print axioms Layout.length_area
#print axioms Fields.output
#print axioms Fields.packet

end Crypto.BlsHashToG2Point
