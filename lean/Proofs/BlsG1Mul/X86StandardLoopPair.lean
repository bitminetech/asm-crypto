import Proofs.BlsG1Mul.X86StandardRoundPair

namespace Crypto.BlsG1Mul.Standard.X86_64
open X86 Crypto.Baseline
open Crypto.X86_64 (byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG1Double (pointValue coordinates)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open EthLib.Cryptography.Bls (G1 Fp)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1700000

structure LoopPost (base : Val) (s t : Cpu) (p : G1 Fp) : Prop where
  pc : t.rip = base+493#64
  live : t.ms = none
  stable : LoopPhase s t
  point : pointValue (byteView t.mem) (t.regs.get .rsp) = coordinates p

theorem loop_pair {base : Val} {authS authT : Authority} (n : Nat) (range : n < 256)
    (s t : Cpu) (siteS : Site base authS s 196#64) (siteT : Site base authT t 196#64)
    (resS : RoundResources base authS s) (resT : RoundResources base authT t)
    (idxS : s.regs.get .r12 = BitVec.ofNat 64 n) (idxT : t.regs.get .r12 = BitVec.ofNat 64 n)
    (p q a b : G1 Fp) (ks kt : Nat)
    (scalarS : (readLimbs s.mem (s.regs.get .r13)).value = ks)
    (scalarT : (readLimbs t.mem (t.regs.get .r13)).value = kt)
    (pointS : pointValue (byteView s.mem) (s.regs.get .rbp) = coordinates p)
    (pointT : pointValue (byteView t.mem) (t.regs.get .rbp) = coordinates q)
    (accS : pointValue (byteView s.mem) (s.regs.get .rsp) = coordinates a)
    (accT : pointValue (byteView t.mem) (t.regs.get .rsp) = coordinates b)
    (same : RoundPublic s t) :
    ∃ x y events, LinkedReplay (family base) authS s events x ∧ LinkedReplay (family base) authT t events y ∧
      LoopPost base s x (Crypto.BlsG1Mul.run ks p (n+1) a) ∧
      LoopPost base t y (Crypto.BlsG1Mul.run kt q (n+1) b) ∧ events.length = (n+1)*roundCount := by
  induction n generalizing s t a b with
  | zero =>
    obtain ⟨x,y,e,rx,ry,sx,sy,len⟩ :=
      round_pair s t (0 : Fin 256) siteS siteT resS resT idxS idxT p q a b pointS pointT accS accT same
    exact ⟨x,y,e,rx,ry,⟨by simpa using sx.pc,sx.live,sx.loop,by simpa [Crypto.BlsG1Mul.run,scalarS] using sx.point⟩,
      ⟨by simpa using sy.pc,sy.live,sy.loop,by simpa [Crypto.BlsG1Mul.run,scalarT] using sy.point⟩,by simpa using len⟩
  | succ n ih =>
    let i : Fin 256 := ⟨n+1,range⟩
    obtain ⟨u,v,e,ru,rv,su,sv,lenFirst⟩ := round_pair s t i siteS siteT resS resT idxS idxT
      p q a b pointS pointT accS accT same
    have pmS := resources_move resS su.loop.sp su.loop.point su.loop.scalar su.loop.frame
    have pmT := resources_move resT sv.loop.sp sv.loop.point sv.loop.scalar sv.loop.frame
    have pcS : u.rip = base+196#64 := by simpa [i] using su.pc
    have pcT : v.rip = base+196#64 := by simpa [i] using sv.pc
    have countS : u.regs.get .r12 = BitVec.ofNat 64 n := by
      rw [su.counter]
      change BitVec.ofNat 64 (n+1)-1#64 = _
      rw [BitVec.ofNat_add]
      bv_omega
    have countT : v.regs.get .r12 = BitVec.ofNat 64 n := by
      rw [sv.counter]
      change BitVec.ofNat 64 (n+1)-1#64 = _
      rw [BitVec.ofNat_add]
      bv_omega
    have scalarU := (congrArg Crypto.P256.ModAdd.Words.value (scalar_preserved resS su.loop.scalar su.loop.frame)).trans scalarS
    have scalarV := (congrArg Crypto.P256.ModAdd.Words.value (scalar_preserved resT sv.loop.scalar sv.loop.frame)).trans scalarT
    have pU := (point_preserved resS su.loop.point su.loop.frame).trans pointS
    have pV := (point_preserved resT sv.loop.point sv.loop.frame).trans pointT
    have valS : pointValue (byteView u.mem) (u.regs.get .rsp) = coordinates (Crypto.BlsG1Mul.round ks (n+1) p a) := by
      simpa only [i,scalarS] using su.point
    have valT : pointValue (byteView v.mem) (v.regs.get .rsp) = coordinates (Crypto.BlsG1Mul.round kt (n+1) q b) := by
      simpa only [i,scalarT] using sv.point
    obtain ⟨x,y,f,rx,ry,sx,sy,len⟩ := ih (by omega) u v (pmS.site pcS su.live) (pmT.site pcT sv.live) pmS pmT countS countT
      _ _ scalarU scalarV pU pV valS valT (same.move_loop su.loop sv.loop)
    refine ⟨x,y,e++f,ru.append rx,rv.append ry,
      ⟨sx.pc,sx.live,su.loop.trans sx.stable,?_⟩,⟨sy.pc,sy.live,sv.loop.trans sy.stable,?_⟩,?_⟩
    · exact sx.point
    · exact sy.point
    · simp only [List.length_append,lenFirst,len,Nat.add_mul,Nat.one_mul]; omega

#print axioms loop_pair
end Crypto.BlsG1Mul.Standard.X86_64
