import Proofs.KzgVerifyCellKzgProofBatch.RISCVRebaseStep
import Proofs.KzgVerifyCellKzgProofBatch.RISCVInterpolationPermissions

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 7500000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Rebase
open Crypto.RISCV64 (CPU Addr Access MemorySchedule BorrowAgreement)
open Crypto.RISCV64.SailPort
open Crypto.Kzg.Interpolate.RISCV64 (SailWrapper BitSail)
variable {P Q : Addr → Prop} {env : MemorySchedule P} {actual : MemorySchedule Q}
  {tick i : Nat} {m n f k : Machine} {s t u x y : CPU} {es : List (List Access)}
theorem transform {base : Addr}
    (later : Tail env actual tick) (sync : SameStep env actual tick i m s k x)
    (run : Crypto.Kzg.Fft.RISCV64.SailRun base env i m s es n t) :
    ∃ f y, Crypto.Kzg.Fft.RISCV64.SailRun base actual (tick + i) k x es f y ∧
      SameStep env actual tick (i + es.length) n t f y ∧ (es = [] → s = t) := by
  induction run generalizing k x with
  | nil => exact ⟨_,_,.nil ..,sync,fun _ => rfl⟩
  | @cons j a b d p q op ast es piece fetch decoded proj step _ ih =>
    obtain ⟨_,_,rest,done,_⟩ := ih (later.next _ _ _)
    rw [← Nat.add_assoc] at rest
    rw [sync.cpu] at rest ⊢
    refine ⟨_,_,.cons (r := piece) (ast := ast) (sync.cpu ▸ fetch) ?_ proj ?_ rest,?_,by simp⟩
    · dsimp only [Crypto.RISCV64.CPU.write] at decoded ⊢
      have mem := congrArg CPU.mem sync.cpu
      have pc := congrArg CPU.pc sync.cpu
      dsimp only [CPU.write] at mem pc
      rw [← sync.ram,← mem,← pc]
      exact decoded
    · rw [← sync.ram]
      exact step
    · simpa only [List.length_cons,Nat.add_assoc,Nat.add_comm 1] using done


theorem rescope {α : Type} {project : Nat × LeanRV64D.instruction → Option α} {width : α → Nat}
    {apply : α → CPU → CPU} {observe : α → CPU → List Access}
    (run : OpSchedule project width apply observe env i m s es n t)
    (eq : env.advance = actual.advance) : OpSchedule project width apply observe actual i m s es n t := by
  induction run with
  | nil => exact .nil ..
  | @cons j a b d p q op ast events decoded proj step _ ih =>
    rw [eq] at ih step ⊢
    exact .cons (ast := ast) (by simpa only [eq] using decoded) proj step ih

inductive Chain {P : Addr → Prop} (env : MemorySchedule P) :
    Nat → Machine → CPU → List (List Access) → Machine → CPU → Prop where
  | wrapper {i m x e n y} (path : SailWrapper env i m x e n y) : Chain env i m x e n y
  | roots {i m x e n y} (path : Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.SailRun env i m x e n y) :
      Chain env i m x e n y
  | poly {i m x e n y} (path : BitSail env i m x e n y) : Chain env i m x e n y
  | fft {i m x e n y} (base : Addr) (path : Crypto.Kzg.Fft.RISCV64.SailRun base env i m x e n y) :
      Chain env i m x e n y
  | power {i m x e n y} (path : Crypto.Kzg.FrPow.RISCV64.SailRun env i m x e n y) :
      Chain env i m x e n y
  | append {i m x e n y d f z} (l : Chain env i m x e n y)
      (r : Chain env (i + e.length) n y d f z) : Chain env i m x (e ++ d) f z

theorem Chain.shift (later : Tail env actual tick) (sync : SameStep env actual tick i m s k x)
    (run : Chain env i m s es n t) :
    ∃ f y, Chain actual (tick + i) k x es f y ∧
      SameStep env actual tick (i + es.length) n t f y := by
  induction run generalizing k x with
  | wrapper path =>
    obtain ⟨_,_,way,last,_⟩ := ops later sync path
    exact ⟨_,_,.wrapper way,last⟩
  | roots path =>
    obtain ⟨_,_,way,last,_⟩ := ops later sync path
    exact ⟨_,_,.roots way,last⟩
  | poly path =>
    obtain ⟨_,_,way,last,_⟩ := ops later sync path
    exact ⟨_,_,.poly way,last⟩
  | fft base path =>
    obtain ⟨_,_,way,last,_⟩ := transform later sync path
    exact ⟨_,_,.fft base way,last⟩
  | power path =>
    obtain ⟨_,_,way,last,_⟩ := ops later sync path
    exact ⟨_,_,.power way,last⟩
  | append _ _ l r =>
    obtain ⟨_,_,left,now⟩ := l sync
    obtain ⟨_,_,right,last⟩ := r now
    rw [← Nat.add_assoc] at right
    exact ⟨_,_,.append left right,by simpa only [List.length_append,Nat.add_assoc] using last⟩

#print axioms transform
#print axioms rescope
#print axioms Chain.shift
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Rebase
