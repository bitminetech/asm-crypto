import Proofs.KzgExtendedCells.ARMWrite
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
namespace Crypto.Kzg.ExtendedCells.ARM64
open Arm64 (State)
open Crypto.Baseline (Address Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint stackRegion stackRegion_slice)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.Kzg.Fft (Request Layout)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.Keccak256 (byteLength)
open Arm64 (State Reg)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_outside writeWords_canWrite)
open Crypto.ARM64.Imported (CPUProjection)
open Crypto.ARM64.Imported (caller_region_read caller_region_write caller_outside_delta canRead_cells_eq canWrite_cells_eq
  canWrite_write64)
open Crypto.HMACSHA256 (regionSlice_valid)
open Crypto.Kzg.Fft (Represents cells)
open Crypto.Kzg.RootsOfUnity (Prefix)
open Crypto.Kzg.BatchInverse (slot)
open Crypto.ARM64.Imported (InstructionObservation)

def iterationBound : Nat := 3 + 268 + 4

inductive Sweep {base : Word} {s : State} (c : Invocation base s) (env : Environment base s) (fpcr : BitVec 32) :
    Nat → Nat → State → Trace → State → Prop where
  | nil {tick u} : Sweep c env fpcr 8192 tick u [] u
  | more {i tick u v w z out f tail}
      (hi : i < 8192)
      (head : Step env tick u (encodeTrace base (localStack s)) v)
      (call : Encoding c env v i (tick + (encodeTrace base (localStack s)).length) fpcr)
      (child : call.Run f w)
      (bump : Step env (tick + (encodeTrace base (localStack s)).length + f.length) w (nextTrace base (localStack s) (position base (i+1))) z)
      (later : Sweep c env fpcr (i+1) (tick + (encodeTrace base (localStack s)).length + f.length + (nextTrace base (localStack s) (position base (i+1))).length)
        z tail out) :
      Sweep c env fpcr i tick u ((encodeTrace base (localStack s)) ++ f ++ (nextTrace base (localStack s) (position base (i+1))) ++ tail) out

variable {base : Word} {s u out : State} {i tick : Nat} {c : Invocation base s} {env : Environment base s} {es : Trace} {fpcr : BitVec 32}

theorem Sweep.check (run : Sweep c env fpcr i tick u es out) :
    Allowed base s es ∧ es.length ≤ (8192 - i) * iterationBound := by
  induction run with
  | nil => exact ⟨(by intro e h;cases h),(by simp)⟩
  | @more i tick u v w z out f tail hi head call child bump later ih =>
    refine ⟨?_,?_⟩
    · intro e h
      simp only [List.mem_append] at h
      rcases h with ((h|h)|h)|h
      · exact head.access _ h
      · exact child.access _ h
      · exact bump.access _ h
      · exact ih.1 _ h
    · have a : (encodeTrace base (localStack s)).length = 3 := rfl
      have b : (nextTrace base (localStack s) (position base (i+1))).length = 4 := rfl
      have cost : f.length ≤ 268 := child.bound
      have tailCost := ih.2
      rw [List.length_append,List.length_append,List.length_append,a,b,
        show 8192 - i = 8192 - (i+1) + 1 by omega,Nat.add_mul,Nat.one_mul]
      exact le_trans (Nat.add_le_add_left tailCost _) (by
        rw [Nat.add_comm _ (_ * _)]
        exact Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left cost 3) 4) _)


theorem sweep_pair {t : State} {d : Invocation base t} {e : Environment base t}
    (im : EncoderImage base s) (jm : EncoderImage base t)
    (stack : s.sp = t.sp) (arr : poly s = poly t) (dst : output s = output t)
    (count : Nat) :
    ∀ {i : Nat}, i + count = 8192 → ∀ {u v : State} (tick : Nat) (x y : BitVec 32),

      Loop base s u i → Loop base t v i →
      ∃ es a b, Sweep c env x i tick u es a ∧
        Sweep d e y i tick v es b ∧
        Loop base s a 8192 ∧ Loop base t b 8192 := by
  induction count with
  | zero =>
    intro i done u v tick x y p q
    rw [Nat.add_zero] at done
    subst i
    exact ⟨[],u,v,.nil,.nil,p,q⟩
  | succ count ih =>
    intro i eq u v tick x y p q
    have hi : i < 8192 := by omega
    obtain ⟨p1,hp,rp⟩ := Loop.issue (tick := tick) c env p hi
    obtain ⟨q1,hq,rq⟩ := Loop.issue (tick := tick) d e q hi
    let f := tick + (encodeTrace base (localStack s)).length
    let g := tick + (encodeTrace base (localStack t)).length
    let left : Encoding c env p1 i f x := ⟨rp.entry,im⟩
    let right : Encoding d e q1 i g y := ⟨rq.entry,jm⟩
    obtain ⟨p2,q2,obs,a,b⟩ := left.pair right stack arr dst
    obtain ⟨p3,ap,pn⟩ := Encoded.advance (tick := f + obs.length) c env
      (a.write left rp) hi
    obtain ⟨q3,aq,qn⟩ := Encoded.advance (tick := g + obs.length) d e
      (b.write right rq) hi
    obtain ⟨tail,pa,qb,sa,sb,pf,qf⟩ := ih (i := i+1) (by omega) (f + obs.length + (nextTrace base (localStack s) (position base (i+1))).length)

      x y pn qn
    refine ⟨_,pa,qb,.more hi hp left a ap sa,?_,pf,qf⟩
    have sp : localStack s = localStack t := by simp only [localStack,stack]
    rw [sp]
    exact .more hi hq right b aq sb

end Crypto.Kzg.ExtendedCells.ARM64
