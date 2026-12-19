import Proofs.BlsPairingCheck.RISCVTravel

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.RISCV64 (CPU Instruction)
open Crypto.AES128CTR.RISCV64 (runDecoded)
open Crypto.BlsMillerLoop (Stack Dispatch Within Unchanged)
open Crypto.BlsMillerLoop.RISCV64 (Carried Returned entered entered_saved call_sp)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions allPerm_eq_of_perm)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents)

variable {start s t u : Crypto.RISCV64.CPU} {sc : BorrowScope} {l : Layout} {es : Trace} {i n k : Nat} {site : Site}
variable {other : Crypto.RISCV64.CPU} {rc : BorrowScope}

variable {xs : List Pair} {p : Pair}

theorem Travel.focus (v : Travel start l s) (d : Input l (memory start) xs)
    (frame : Frame l (stack start).full) (hi : i < l.count) (get : xs[i]? = some p) :
    readPair (memory s) (l.current i) = p ∧ (readPair (memory s) (l.current i)).Valid := by
  have hi' : i < xs.length := by rw [d.count];exact hi
  have h := (d.keep frame (v.kept.input frame)).contents i hi'
  rw [List.getElem?_eq_getElem hi',Option.some.injEq] at get
  exact ⟨h.1.trans get,h.1.symm ▸ h.2⟩

structure G1Step (start : Crypto.RISCV64.CPU) (l : Layout) (k : Nat) (p : Pair) (s t : Crypto.RISCV64.CPU) : Prop where
  returned : Returned s t
  effect : Effect (l.g1Dest k) (stack start).full (memory s) (memory t)
  impact : Impact l (stack start) (memory s) (memory t)
  value : G1Result (memory t) (l.row k) p

theorem ChildEntry.g1_step {base : Word} {c : BlsG1Affine.RISCV64.Invocation base}
    (h : ChildEntry start sc l i k .g1 c.cpu) (hk : k < 4)
    (eq : readPair (memory c.cpu) (l.current i) = p)
    (out : BlsG1Affine.RISCV64.SerialResult c t) : G1Step start l k p c.cpu t := by
  have a : G1Args l i k c.cpu := h.args
  have both := a.effect (st := stack start) h.fits (by change 1376 ≤ 3840;decide)
    h.access.frame hk h.stack out
  exact ⟨returned_g1 out,both.1,both.2,a.result eq out⟩

theorem ChildEntry.paired_g1 (h : Related start other)
    (one : ChildEntry start sc l i k .g1 s) (two : ChildEntry other rc l i k .g1 t)
    (data : AffineData start sc l) (info : AffineData other rc l)
    (v : Travel start l s) (w : Travel other l t)
    (d : Input l (memory start) xs) (e : Input l (memory other) xs)
    (hi : i < l.count) (hk : k < 4) (get : xs[i]? = some p) :
    ∃ u z es, es.length ≤ BlsG1Affine.RISCV64.instructionBound ∧
      Path start sc s es u ∧ Path other rc t es z ∧
      G1Step start l k p s u ∧ G1Step other l k p t z := by
  obtain ⟨ls,lv⟩ := v.focus d one.access.frame hi get
  obtain ⟨rs,rv⟩ := w.focus e two.access.frame hi get
  obtain ⟨a,ea,pa⟩ := one.g1_invocation data v hi hk lv
  have aligned := two.g1_invocation info w hi hk rv
  have eq : g1Base start.pc = g1Base other.pc := congrArg g1Base h.pc
  rw [← eq] at aligned
  obtain ⟨b,eb,pb⟩ := aligned
  subst s t
  obtain ⟨u,z,es,length,left,right,r,q⟩ :=
    Entered.g1_pair h a b pa pb one.toEntered two.toEntered
  exact ⟨u,z,es,length,left,right,one.g1_step hk ls r,two.g1_step hk rs q⟩

structure G2Step (start : Crypto.RISCV64.CPU) (l : Layout) (k : Nat) (p : Pair) (s t : Crypto.RISCV64.CPU) : Prop where
  returned : Returned s t
  effect : Effect (l.g2Dest k) (stack start).full (memory s) (memory t)
  impact : Impact l (stack start) (memory s) (memory t)
  value : G2Result (memory t) (l.row k) p

theorem ChildEntry.g2_step {base : Word} {c : BlsG2Affine.RISCV64.Invocation base}
    (h : ChildEntry start sc l i k .g2 c.cpu) (hk : k < 4)
    (eq : readPair (memory c.cpu) (l.current i) = p)
    (out : BlsG2Affine.RISCV64.SerialResult c t) : G2Step start l k p c.cpu t := by
  have a : G2Args l i k c.cpu := h.args.1
  have both := a.effect (st := stack start) h.fits (by change 1648 ≤ 3840;decide)
    h.access.frame hk h.stack out
  exact ⟨returned_g2 out,both.1,both.2,a.result eq out⟩

theorem ChildEntry.paired_g2 (h : Related start other)
    (one : ChildEntry start sc l i k .g2 s) (two : ChildEntry other rc l i k .g2 t)
    (data : AffineData start sc l) (info : AffineData other rc l)
    (v : Travel start l s) (w : Travel other l t)
    (d : Input l (memory start) xs) (e : Input l (memory other) xs)
    (hi : i < l.count) (hk : k < 4) (get : xs[i]? = some p) :
    ∃ u z es, es.length ≤ BlsG2Affine.RISCV64.instructionBound ∧
      Path start sc s es u ∧ Path other rc t es z ∧
      G2Step start l k p s u ∧ G2Step other l k p t z := by
  obtain ⟨ls,lv⟩ := v.focus d one.access.frame hi get
  obtain ⟨rs,rv⟩ := w.focus e two.access.frame hi get
  obtain ⟨a,ea,pa⟩ := one.g2_invocation data v hi hk lv
  have aligned := two.g2_invocation info w hi hk rv
  have eq : g2Base start.pc = g2Base other.pc := congrArg g2Base h.pc
  rw [← eq] at aligned
  obtain ⟨b,eb,pb⟩ := aligned
  subst s t
  obtain ⟨u,z,es,length,left,right,r,q⟩ :=
    Entered.g2_pair h a b pa pb one.toEntered two.toEntered
  exact ⟨u,z,es,length,left,right,one.g2_step hk ls r,two.g2_step hk rs q⟩

#print axioms Travel.focus
#print axioms ChildEntry.g1_step
#print axioms ChildEntry.paired_g1
#print axioms ChildEntry.g2_step
#print axioms ChildEntry.paired_g2

end Crypto.BlsPairingCheck.RISCV64
