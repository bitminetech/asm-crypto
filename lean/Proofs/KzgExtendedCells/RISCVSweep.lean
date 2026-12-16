import Proofs.KzgExtendedCells.RISCVWrite
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
namespace Crypto.Kzg.ExtendedCells.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Address Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint stackRegion stackRegion_slice)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.Kzg.Fft (Request Layout)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.Keccak256 (byteLength)
open Crypto.RISCV64 (Reg reg_put Access memoryEvent)
open Crypto.Kzg.FrInverse.RISCV64 (framed entered_frame_matches)
open Crypto.ARM64.Imported (caller_region_read caller_region_write caller_outside_delta canRead_cells_eq canWrite_cells_eq
  canWrite_write64)
open Crypto.HMACSHA256 (regionSlice_valid)
open Crypto.Kzg.Fft (Represents cells)
open Crypto.Kzg.RootsOfUnity (Prefix)
open Crypto.Kzg.BatchInverse (slot)
open Crypto.RISCV64.SailPort

def iterationBound : Nat := 3 + FrToBytes.RISCV64.stepBound + 4

inductive Sweep {base : Addr} {s : CPU} (c : Invocation base s) (env : Environment base s) :
    Nat → Nat → Machine → CPU → Trace → Machine → CPU → Prop where
  | nil {tick m u} : Sweep c env 8192 tick m u [] m u
  | more {i tick m j k l n u v w z out f tail}
      (hi : i < 8192)
      (head : Step env tick m u (encodeTrace base) j v)
      (call : Encoding c env v i (tick + (encodeTrace base).length) j)
      (child : call.Run f k w)
      (bump : Step env (tick + (encodeTrace base).length + f.length) k w (nextTrace base) l z)
      (later : Sweep c env (i+1) (tick + (encodeTrace base).length + f.length + (nextTrace base).length)
        l z tail n out) :
      Sweep c env i tick m u ((encodeTrace base) ++ f ++ (nextTrace base) ++ tail) n out

variable {base : Addr} {s u out : CPU} {i tick : Nat} {c : Invocation base s} {env : Environment base s} {es : Trace} {m n : Machine}

theorem Sweep.check (run : Sweep c env i tick m u es n out) :
    Allowed base s es ∧ es.length ≤ (8192 - i) * iterationBound ∧ SystemRegistersAgree m n := by
  induction run with
  | nil => exact ⟨(by intro e h;cases h),(by simp),fun _ _ => rfl⟩
  | @more i tick m j k l n u v w z out f tail hi head call child bump later ih =>
    refine ⟨?_,?_,head.system.trans (child.system.trans (bump.system.trans ih.2.2))⟩
    · intro e h
      simp only [List.mem_append] at h
      rcases h with ((h|h)|h)|h
      · exact head.access _ h
      · exact child.access _ h
      · exact bump.access _ h
      · exact ih.1 _ h
    · have a : (encodeTrace base).length = 3 := rfl
      have b : (nextTrace base).length = 4 := rfl
      have cost : f.length ≤ FrToBytes.RISCV64.stepBound := child.bound
      have tailCost := ih.2.1
      rw [List.length_append,List.length_append,List.length_append,a,b,
        show 8192 - i = 8192 - (i+1) + 1 by omega,Nat.add_mul,Nat.one_mul]
      exact le_trans (Nat.add_le_add_left tailCost _) (by
        rw [Nat.add_comm _ (_ * _)]
        exact Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left cost 3) 4) _)

theorem Sweep.alive (run : Sweep c env i tick m u es n out) (entry : StateAgrees m u) :
    StateAgrees n out := by
  induction run with
  | nil => exact entry
  | more _ _ _ _ bump _ ih => exact ih bump.state

theorem sweep_pair {t : CPU} {d : Invocation base t} {e : Environment base t}
    (im : EncoderImage base s) (jm : EncoderImage base t)
    (stack : s.reg 2#5 = t.reg 2#5) (arr : poly s = poly t) (dst : output s = output t)
    (count : Nat) :
    ∀ {i : Nat}, i + count = 8192 → ∀ {u v : CPU} (tick : Nat) {x y : Machine},
      ScalarBoard x → StateAgrees x u → ScalarBoard y → StateAgrees y v →
      Loop base s u i → Loop base t v i →
      ∃ es l r a b, Sweep c env i tick x u es l a ∧
        Sweep d e i tick y v es r b ∧
        Loop base s a 8192 ∧ Loop base t b 8192 := by
  induction count with
  | zero =>
    intro i done u v tick x y bx ax by' ay p q
    rw [Nat.add_zero] at done
    subst i
    exact ⟨[],x,y,u,v,.nil,.nil,p,q⟩
  | succ count ih =>
    intro i eq u v tick x y bx ax by' ay p q
    have hi : i < 8192 := by omega
    obtain ⟨j,p1,hp,rp⟩ := Loop.issue (tick := tick) c env bx ax p hi
    obtain ⟨k,q1,hq,rq⟩ := Loop.issue (tick := tick) d e by' ay q hi
    let f := tick + (encodeTrace base).length
    let g := tick + (encodeTrace base).length
    let left : Encoding c env p1 i f j := ⟨rp.entry,im,bx.of_system hp.system,hp.state⟩
    let right : Encoding d e q1 i g k := ⟨rq.entry,jm,by'.of_system hq.system,hq.state⟩
    obtain ⟨p2,q2,obs,l,r,a,b⟩ := left.pair right stack arr dst
    obtain ⟨l1,p3,ap,pn⟩ := Encoded.advance (tick := f + obs.length) c env
      (left.board.of_system a.system) a.state (a.write left rp) hi
    obtain ⟨r1,q3,aq,qn⟩ := Encoded.advance (tick := g + obs.length) d e
      (right.board.of_system b.system) b.state (b.write right rq) hi
    obtain ⟨tail,l2,r2,pa,qb,sa,sb,pf,qf⟩ := ih (i := i+1) (by omega) (f + obs.length + (nextTrace base).length)
      (left.board.of_system (a.system.trans ap.system)) ap.state (right.board.of_system (b.system.trans aq.system)) aq.state
      pn qn
    refine ⟨_,l2,r2,pa,qb,.more hi hp left a ap sa,?_,pf,qf⟩
    exact .more hi hq right b aq sb

end Crypto.Kzg.ExtendedCells.RISCV64
