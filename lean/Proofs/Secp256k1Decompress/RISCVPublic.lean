import Proofs.X25519Invert.RISCV64Public
import Proofs.Secp256k1Decompress.RISCVFront

namespace Crypto.Secp256k1.Decompress.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.X25519.Invert.RISCV64 (Op execute observations DataGrants dataGrants_append)
open Crypto.RISCV64 (Reg Access)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8800000

open Crypto.RISCV64.Linked (Replay)
open EthLib.Base.ByteOrder (toBE)
open Crypto.X25519.Invert.RISCV64 (Op observations observations_append execute projectAll public_fragment)
open Crypto.Poly1305.RISCV64 (PublicFlow publicPath)
private theorem same_two {s t : CPU} {a b : Reg}
    (pc : s.pc = t.pc) (sameA : s.reg a = t.reg a) (sameB : s.reg b = t.reg b) :
    PublicFlow [a,b] s t := by
  refine ⟨pc, ?_⟩
  intro r h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact sameA
  · exact sameB


theorem store_public {base : BitVec 64} {s t u v : CPU} (same : SamePublic s t) (y : Bool)
    (x : Positioned base s u (atStore y)) (z : Positioned base t v (atStore y))
    (a : Stored base s u (store y u) y) (b : Stored base t v (store y v) y) :
    storeTrace y u = storeTrace y v := by
  have pc := x.pc.trans z.pc.symm
  have sp := x.stack.trans (same.local_eq.trans z.stack.symm)
  have dst := x.destination.trans (same.output.trans z.destination.symm)

  have flow : PublicFlow [2#5, 18#5] u v := same_two pc sp dst
  have check : ((projectAll (storeCode y)).bind fun insns => publicPath insns [2#5, 18#5]).isSome = true := by
    cases y <;> decide +kernel
  obtain ⟨_,cert⟩ := Option.isSome_iff_exists.mp check
  exact (public_fragment flow cert).1

theorem end_public {base : BitVec 64} {s t u v : CPU} (same : SamePublic s t)
    (x : Positioned base s u (pastStore true)) (z : Positioned base t v (pastStore true)) :
    endTrace u = endTrace v := by
  have pc := x.pc.trans z.pc.symm

  have e (w : CPU) : endTrace w = [[.fetch w.pc 2]] := rfl
  rw [e,e,pc]

theorem serialize_public {base : BitVec 64} {s t : CPU}
    (left : Invocation base s) (right : Invocation base t) (same : SamePublic s t)
    {u v : CPU} {p q} {x y : Nat × Nat}
    (first : Replay (imagesAt base) s p u) (second : Replay (imagesAt base) t q v)
    (r : Converted base s u x) (d : Converted base t v y) :
    serializeTrace u = serializeTrace v := by
  have l : Positioned base s u (atStore false) := ⟨r.pc,r.stack,r.destination⟩
  have m : Positioned base t v (atStore false) := ⟨d.pc,d.stack,d.destination⟩
  obtain ⟨a,b⟩ := left.write_path first false l
  obtain ⟨e,f⟩ := right.write_path second false m
  have g := (left.write_path (first.append a) true b.pos).2
  have h := (right.write_path (second.append e) true f.pos).2
  unfold serializeTrace
  rw [store_public same false l m b f,store_public same true b.pos f.pos g h,end_public same g.pos h.pos]

end Crypto.Secp256k1.Decompress.RISCV64
