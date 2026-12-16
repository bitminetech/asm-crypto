import Proofs.KzgExtendedCells.X86Write
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
namespace Crypto.Kzg.ExtendedCells.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.Baseline (Address Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint stackRegion stackRegion_slice)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.Kzg.Fft (Request Layout)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrPow.X86_64 (same_cell_of_read abiPlatform)
open Crypto.Kzg.FrInverse.X86_64 (framed framed_stack framed_pc)
open Crypto.X86_64 (byteView_write64)
open Crypto.ARM64.Imported (caller_region_read caller_region_write caller_outside_delta canRead_cells_eq canWrite_cells_eq
  canWrite_write64)
open Crypto.HMACSHA256 (regionSlice_valid)
open Crypto.Kzg.Fft (Represents cells)
open Crypto.Kzg.RootsOfUnity (Prefix)
open Crypto.Kzg.BatchInverse (slot)
open Crypto.X86_64 (Event)

def iterationBound : Nat := 3 + FrToBytes.X86_64.stepBound + 4

inductive Sweep {profile : Profile} {base : Val} {s : Cpu} (c : Invocation profile base s) (env : Environment c) :
    Nat → Nat → Cpu → Trace → Cpu → Prop where
  | nil {tick u} : Sweep c env 8192 tick u [] u
  | more {i tick u v w z out f tail}
      (hi : i < 8192)
      (head : Step (c := c) env tick u (encodeTrace base (s.regs.get .rsp - 56#64)) v)
      (call : Encoding c env v i (tick + (encodeTrace base (s.regs.get .rsp - 56#64)).length))
      (child : call.Run f w)
      (bump : Step (c := c) env (tick + (encodeTrace base (s.regs.get .rsp - 56#64)).length + f.length) w (nextTrace base) z)
      (later : Sweep c env (i+1) (tick + (encodeTrace base (s.regs.get .rsp - 56#64)).length + f.length + (nextTrace base).length)
        z tail out) :
      Sweep c env i tick u ((encodeTrace base (s.regs.get .rsp - 56#64)) ++ f ++ (nextTrace base) ++ tail) out

variable {profile : Profile} {base : Val} {s u out : Cpu} {i tick : Nat} {c : Invocation profile base s} {env : Environment c} {es : Trace}

theorem Sweep.check (run : Sweep c env i tick u es out) :
    Allowed profile base s es ∧ es.length ≤ (8192 - i) * iterationBound := by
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
    · have a : (encodeTrace base (s.regs.get .rsp - 56#64)).length = 3 := rfl
      have b : (nextTrace base).length = 4 := rfl
      have cost : f.length ≤ FrToBytes.X86_64.stepBound := child.bound
      have tailCost := ih.2
      rw [List.length_append,List.length_append,List.length_append,a,b,
        show 8192 - i = 8192 - (i+1) + 1 by omega,Nat.add_mul,Nat.one_mul]
      exact le_trans (Nat.add_le_add_left tailCost _) (by
        rw [Nat.add_comm _ (_ * _)]
        exact Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left cost 3) 4) _)


theorem sweep_pair {t : Cpu} {d : Invocation profile base t} {e : Environment d}
    (im : EncoderImage base s) (jm : EncoderImage base t)
    (stack : s.regs.get .rsp = t.regs.get .rsp) (arr : poly s = poly t) (dst : output s = output t)
    (count : Nat) :
    ∀ {i : Nat}, i + count = 8192 → ∀ {u v : Cpu} (tick : Nat),

      Loop profile base s u i → Loop profile base t v i →
      ∃ es a b, Sweep c env i tick u es a ∧
        Sweep d e i tick v es b ∧
        Loop profile base s a 8192 ∧ Loop profile base t b 8192 := by
  induction count with
  | zero =>
    intro i done u v tick  p q
    rw [Nat.add_zero] at done
    subst i
    exact ⟨[],u,v,.nil,.nil,p,q⟩
  | succ count ih =>
    intro i eq u v tick  p q
    have hi : i < 8192 := by omega
    obtain ⟨p1,hp,rp⟩ := Loop.issue (tick := tick) c env p hi
    obtain ⟨q1,hq,rq⟩ := Loop.issue (tick := tick) d e q hi
    let f := tick + (encodeTrace base (s.regs.get .rsp - 56#64)).length
    let g := tick + (encodeTrace base (t.regs.get .rsp - 56#64)).length
    let left : Encoding c env p1 i f := ⟨rp.entry,im⟩
    let right : Encoding d e q1 i g := ⟨rq.entry,jm⟩
    obtain ⟨p2,q2,obs,a,b⟩ := left.pair right stack arr dst
    obtain ⟨p3,ap,pn⟩ := Encoded.advance (tick := f + obs.length) c env
      (a.write left rp) hi
    obtain ⟨q3,aq,qn⟩ := Encoded.advance (tick := g + obs.length) d e
      (b.write right rq) hi
    obtain ⟨tail,pa,qb,sa,sb,pf,qf⟩ := ih (i := i+1) (by omega) (f + obs.length + (nextTrace base).length)

      pn qn
    refine ⟨_,pa,qb,.more hi hp left a ap sa,?_,pf,qf⟩
    rw [stack]
    exact .more hi hq right b aq sb

end Crypto.Kzg.ExtendedCells.X86_64
