import Proofs.KzgVerifyImpl.RISCVJourney

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyImpl.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {l : Layout} {a s t : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)
open Crypto.KzgVerifyImpl.Image

variable {arg : Input} {b : CPU}

open Crypto.Baseline (BorrowScope)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents Observation)
variable {sc : BorrowScope}

variable (p : Setup l arg base sc a) (q : Setup l arg base sc b) (same : Same a b)
include p q same

theorem Setup.step_negY :
    Step l arg base sc a b (some .start) (some .negY) (7 + 64) := by
  intro s t h r
  change At l arg base a s .start at h
  change At l arg base b t .start at r
  obtain ⟨e,n,i,j⟩ := launch_pair p.entry q.entry .negY h r same.sp
  have x := At.launch (site := .negY) p.entry h
  have y := At.launch (site := .negY) q.entry r
  obtain ⟨z,m,rx,ry,hu,hv⟩ := neg_pair (late := false) p.entry q.entry x y
    (p.negY x) (q.negY y) same.sp
  exact ⟨nativeEvents e ++ nativeEvents z,_,_,by rw [List.length_append];simp only [nativeEvents,List.length_map];exact Nat.add_le_add n m,
    .append (.wrapper (p.entry.image _ (h.path.effect p.entry)) i) (.neg (p.negY x) rfl rx),
    .append (.wrapper (q.entry.image _ (r.path.effect q.entry)) j) (.neg (q.negY y) rfl ry),hu,hv⟩

theorem Setup.step_canonY :
    Step l arg base sc a b (some .negY) (some .canonY) (7 + Crypto.Kzg.G1Fft.RISCV64.Session.Canonical.cost) := by
  intro s t h r
  change At l arg base a s .negY at h
  change At l arg base b t .negY at r
  obtain ⟨e,n,i,j⟩ := launch_pair p.entry q.entry .canonY h r same.sp
  have x := At.launch (site := .canonY) p.entry h
  have y := At.launch (site := .canonY) q.entry r
  obtain ⟨z,u,v,m,rx,ry,hu,hv⟩ := canon_pair (late := false) p.entry q.entry x y
    (p.canonY x) (q.canonY y) same.sp
  exact ⟨nativeEvents e ++ nativeEvents z,u,v,by rw [List.length_append];simp only [nativeEvents,List.length_map];exact Nat.add_le_add n m,
    .append (.wrapper (p.entry.image _ (h.path.effect p.entry)) i) (.canon (v := canonCall p.entry x (p.canonY x)) rfl rx),
    .append (.wrapper (q.entry.image _ (r.path.effect q.entry)) j) (.canon (v := canonCall q.entry y (q.canonY y)) rfl ry),hu,hv⟩

theorem Setup.step_genP :
    Step l arg base sc a b (some .canonY) (some .genP) 302 := by
  intro s t h r
  change At l arg base a s .canonY at h
  change At l arg base b t .canonY at r
  obtain ⟨e,u,v,n,x,y,hu,hv⟩ := generator_pair p.entry q.entry p.materials q.materials h r same.sp
  exact ⟨nativeEvents e,u,v,by simpa only [nativeEvents,List.length_map] using n,
    .wrapper (p.entry.image _ (h.path.effect p.entry)) x,.wrapper (q.entry.image _ (r.path.effect q.entry)) y,hu,hv⟩

theorem Setup.step_mulP :
    Step l arg base sc a b (some .genP) (some .mulP) (7 + Crypto.Kzg.G1Fft.RISCV64.Session.Multiply.cost) := by
  intro s t h r
  change At l arg base a s .genP at h
  change At l arg base b t .genP at r
  obtain ⟨e,n,i,j⟩ := launch_pair p.entry q.entry .mulP h r same.sp
  have x := At.launch (site := .mulP) p.entry h
  have y := At.launch (site := .mulP) q.entry r
  obtain ⟨z,u,v,m,rx,ry,hu,hv⟩ := mulP_pair p.entry q.entry x y
    (p.mulP x) (q.mulP y) same.sp
  exact ⟨nativeEvents e ++ nativeEvents z,u,v,by rw [List.length_append];simp only [nativeEvents,List.length_map];exact Nat.add_le_add n m,
    .append (.wrapper (p.entry.image _ (h.path.effect p.entry)) i) (.mulP (p.mulP x).grants (p.mulP x).loaded x.regs.pc rx),
    .append (.wrapper (q.entry.image _ (r.path.effect q.entry)) j) (.mulP (q.mulP y).grants (q.mulP y).loaded y.regs.pc ry),hu,hv⟩

theorem Setup.step_addP :
    Step l arg base sc a b (some .mulP) (some .addP) (7 + Crypto.BlsG1Add.Standard.RISCV64.Ambient.Fft.cost) := by
  intro s t h r
  change At l arg base a s .mulP at h
  change At l arg base b t .mulP at r
  obtain ⟨e,n,i,j⟩ := launch_pair p.entry q.entry .addP h r same.sp
  have x := At.launch (site := .addP) p.entry h
  have y := At.launch (site := .addP) q.entry r
  obtain ⟨z,u,v,m,rx,ry,hu,hv⟩ := addP_pair p.entry q.entry x y
    (p.addP x) (q.addP y) same.sp
  exact ⟨nativeEvents e ++ nativeEvents z,u,v,by rw [List.length_append];simp only [nativeEvents,List.length_map];exact Nat.add_le_add n m,
    .append (.wrapper (p.entry.image _ (h.path.effect p.entry)) i) (.addP (p.addP x).placed x.regs.pc rx),
    .append (.wrapper (q.entry.image _ (r.path.effect q.entry)) j) (.addP (q.addP y).placed y.regs.pc ry),hu,hv⟩

theorem Setup.step_genH :
    Step l arg base sc a b (some .addP) (some .genH) 328 := by
  intro s t h r
  change At l arg base a s .addP at h
  change At l arg base b t .addP at r
  obtain ⟨e,u,v,n,x,y,hu,hv⟩ := genH_pair p.entry q.entry p.materials q.materials p.pad q.pad h r same.sp
  exact ⟨nativeEvents e,u,v,by simpa only [nativeEvents,List.length_map] using n,
    .wrapper (p.entry.image _ (h.path.effect p.entry)) x,.wrapper (q.entry.image _ (r.path.effect q.entry)) y,hu,hv⟩

theorem Setup.step_negH :
    Step l arg base sc a b (some .genH) (some .negH) (7 + 175) := by
  intro s t h r
  change At l arg base a s .genH at h
  change At l arg base b t .genH at r
  obtain ⟨e,n,i,j⟩ := launch_pair p.entry q.entry .negH h r same.sp
  have x := At.launch (site := .negH) p.entry h
  have y := At.launch (site := .negH) q.entry r
  obtain ⟨z,u,v,m,rx,ry,keep,keep2,hu,hv⟩ := flip_pair p.entry q.entry p.materials q.materials x y
    (p.negH x) (q.negH y) same.sp
  exact ⟨nativeEvents e ++ nativeEvents z,u,v,by rw [List.length_append];simp only [nativeEvents,List.length_map];exact Nat.add_le_add n m,
    .append (.wrapper (p.entry.image _ (h.path.effect p.entry)) i) (.flip (p.negH x).placed keep x.regs.pc rx),
    .append (.wrapper (q.entry.image _ (r.path.effect q.entry)) j) (.flip (q.negH y).placed keep2 y.regs.pc ry),hu,hv⟩

theorem Setup.step_copy :
    Step l arg base sc a b (some .negH) (some .copy) 151 := by
  intro s t h r
  change At l arg base a s .negH at h
  change At l arg base b t .negH at r
  obtain ⟨e,u,v,n,x,y,hu,hv⟩ := copy_pair p.entry q.entry p.materials q.materials h r same.sp
  exact ⟨nativeEvents e,u,v,by simpa only [nativeEvents,List.length_map] using n,
    .wrapper (p.entry.image _ (h.path.effect p.entry)) x,.wrapper (q.entry.image _ (r.path.effect q.entry)) y,hu,hv⟩

theorem Setup.step_negZ :
    Step l arg base sc a b (some .copy) (some .negZ) (7 + 64) := by
  intro s t h r
  change At l arg base a s .copy at h
  change At l arg base b t .copy at r
  obtain ⟨e,n,i,j⟩ := launch_pair p.entry q.entry .negZ h r same.sp
  have x := At.launch (site := .negZ) p.entry h
  have y := At.launch (site := .negZ) q.entry r
  obtain ⟨z,m,rx,ry,hu,hv⟩ := neg_pair (late := true) p.entry q.entry x y
    (p.negZ x) (q.negZ y) same.sp
  exact ⟨nativeEvents e ++ nativeEvents z,_,_,by rw [List.length_append];simp only [nativeEvents,List.length_map];exact Nat.add_le_add n m,
    .append (.wrapper (p.entry.image _ (h.path.effect p.entry)) i) (.neg (p.negZ x) rfl rx),
    .append (.wrapper (q.entry.image _ (r.path.effect q.entry)) j) (.neg (q.negZ y) rfl ry),hu,hv⟩

theorem Setup.step_canonZ :
    Step l arg base sc a b (some .negZ) (some .canonZ) (7 + Crypto.Kzg.G1Fft.RISCV64.Session.Canonical.cost) := by
  intro s t h r
  change At l arg base a s .negZ at h
  change At l arg base b t .negZ at r
  obtain ⟨e,n,i,j⟩ := launch_pair p.entry q.entry .canonZ h r same.sp
  have x := At.launch (site := .canonZ) p.entry h
  have y := At.launch (site := .canonZ) q.entry r
  obtain ⟨z,u,v,m,rx,ry,hu,hv⟩ := canon_pair (late := true) p.entry q.entry x y
    (p.canonZ x) (q.canonZ y) same.sp
  exact ⟨nativeEvents e ++ nativeEvents z,u,v,by rw [List.length_append];simp only [nativeEvents,List.length_map];exact Nat.add_le_add n m,
    .append (.wrapper (p.entry.image _ (h.path.effect p.entry)) i) (.canon (v := canonCall p.entry x (p.canonZ x)) rfl rx),
    .append (.wrapper (q.entry.image _ (r.path.effect q.entry)) j) (.canon (v := canonCall q.entry y (q.canonZ y)) rfl ry),hu,hv⟩

theorem Setup.step_genQ :
    Step l arg base sc a b (some .canonZ) (some .genQ) 328 := by
  intro s t h r
  change At l arg base a s .canonZ at h
  change At l arg base b t .canonZ at r
  obtain ⟨e,u,v,n,x,y,hu,hv⟩ := genQ_pair p.entry q.entry p.materials q.materials p.pad q.pad h r same.sp
  exact ⟨nativeEvents e,u,v,by simpa only [nativeEvents,List.length_map] using n,
    .wrapper (p.entry.image _ (h.path.effect p.entry)) x,.wrapper (q.entry.image _ (r.path.effect q.entry)) y,hu,hv⟩

theorem Setup.step_mulQ :
    Step l arg base sc a b (some .genQ) (some .mulQ) (7 + Crypto.BlsG2Mul.Standard.RISCV64.stepsBound) := by
  intro s t h r
  change At l arg base a s .genQ at h
  change At l arg base b t .genQ at r
  obtain ⟨e,n,i,j⟩ := launch_pair p.entry q.entry .mulQ h r same.sp
  have x := At.launch (site := .mulQ) p.entry h
  have y := At.launch (site := .mulQ) q.entry r
  obtain ⟨z,u,v,m,rx,ry,hu,hv⟩ := mulQ_pair p.entry q.entry x y
    (p.mulQ x) (q.mulQ y) same.sp
  exact ⟨nativeEvents e ++ nativeEvents z,u,v,by rw [List.length_append];simp only [nativeEvents,List.length_map];exact Nat.add_le_add n m,
    .append (.wrapper (p.entry.image _ (h.path.effect p.entry)) i) (.mulQ (p.mulQ x).placed (p.mulQ x).placed.loaded x.regs.pc rx),
    .append (.wrapper (q.entry.image _ (r.path.effect q.entry)) j) (.mulQ (q.mulQ y).placed (q.mulQ y).placed.loaded y.regs.pc ry),hu,hv⟩

theorem Setup.step_addQ :
    Step l arg base sc a b (some .mulQ) (some .addQ) (7 + Crypto.BlsG2Add.RISCV64.traceBound) := by
  intro s t h r
  change At l arg base a s .mulQ at h
  change At l arg base b t .mulQ at r
  obtain ⟨e,n,i,j⟩ := launch_pair p.entry q.entry .addQ h r same.sp
  have x := At.launch (site := .addQ) p.entry h
  have y := At.launch (site := .addQ) q.entry r
  obtain ⟨z,u,v,m,rx,ry,hu,hv⟩ := addQ_pair p.entry q.entry x y
    (p.addQ x) (q.addQ y) same.sp
  exact ⟨nativeEvents e ++ nativeEvents z,u,v,by rw [List.length_append];simp only [nativeEvents,List.length_map];exact Nat.add_le_add n m,
    .append (.wrapper (p.entry.image _ (h.path.effect p.entry)) i) (.addQ x.regs.pc rx),
    .append (.wrapper (q.entry.image _ (r.path.effect q.entry)) j) (.addQ y.regs.pc ry),hu,hv⟩

theorem Setup.step_count :
    Step l arg base sc a b (some .addQ) (some .count) 2 := by
  intro s t h r
  change At l arg base a s .addQ at h
  change At l arg base b t .addQ at r
  obtain ⟨e,u,v,n,x,y,hu,hv⟩ := publish_pair p.entry q.entry h r same.sp
  exact ⟨nativeEvents e,u,v,by simpa only [nativeEvents,List.length_map] using n,
    .wrapper (p.entry.image _ (h.path.effect p.entry)) x,.wrapper (q.entry.image _ (r.path.effect q.entry)) y,hu,hv⟩

theorem Setup.step_pairing :
    Step l arg base sc a b (some .count) none (7 + Crypto.BlsPairingCheck.RISCV64.instructionBound 2) := by
  intro s t h r
  change At l arg base a s .count at h
  change At l arg base b t .count at r
  obtain ⟨e,n,i,j⟩ := launch_pair p.entry q.entry .pairing h r same.sp
  have x := At.launch (site := .pairing) p.entry h
  have y := At.launch (site := .pairing) q.entry r
  obtain ⟨z,u,v,m,rx,ry,o,w,hu,hv⟩ := pairing_pair p.entry q.entry x y
    (p.pairing x) (q.pairing y) same.sp
  exact ⟨nativeEvents e ++ z,u,v,by rw [List.length_append];simp only [nativeEvents,List.length_map];exact Nat.add_le_add n m,
    .append (.wrapper (p.entry.image _ (h.path.effect p.entry)) i) (.pairing x.regs.pc rx o),
    .append (.wrapper (q.entry.image _ (r.path.effect q.entry)) j) (.pairing y.regs.pc ry w),hu,hv⟩

noncomputable def bodyBound : Nat :=
  (7 + 64) +
  (7 + Crypto.Kzg.G1Fft.RISCV64.Session.Canonical.cost) +
  302 +
  (7 + Crypto.Kzg.G1Fft.RISCV64.Session.Multiply.cost) +
  (7 + Crypto.BlsG1Add.Standard.RISCV64.Ambient.Fft.cost) +
  328 +
  (7 + 175) +
  151 +
  (7 + 64) +
  (7 + Crypto.Kzg.G1Fft.RISCV64.Session.Canonical.cost) +
  328 +
  (7 + Crypto.BlsG2Mul.Standard.RISCV64.stepsBound) +
  (7 + Crypto.BlsG2Add.RISCV64.traceBound) +
  2 +
  (7 + Crypto.BlsPairingCheck.RISCV64.instructionBound 2)

theorem Setup.body : Step l arg base sc a b (some .start) none bodyBound := by
  exact Step.compose (Step.compose (Step.compose (Step.compose (Step.compose (Step.compose (Step.compose (Step.compose (Step.compose (Step.compose (Step.compose (Step.compose (Step.compose (Step.compose (p.step_negY q same)
    (p.step_canonY q same))
    (p.step_genP q same))
    (p.step_mulP q same))
    (p.step_addP q same))
    (p.step_genH q same))
    (p.step_negH q same))
    (p.step_copy q same))
    (p.step_negZ q same))
    (p.step_canonZ q same))
    (p.step_genQ q same))
    (p.step_mulQ q same))
    (p.step_addQ q same))
    (p.step_count q same))
    (p.step_pairing q same)

#print axioms Setup.step_negY
#print axioms Setup.step_canonY
#print axioms Setup.step_genP
#print axioms Setup.step_mulP
#print axioms Setup.step_addP
#print axioms Setup.step_genH
#print axioms Setup.step_negH
#print axioms Setup.step_copy
#print axioms Setup.step_negZ
#print axioms Setup.step_canonZ
#print axioms Setup.step_genQ
#print axioms Setup.step_mulQ
#print axioms Setup.step_addQ
#print axioms Setup.step_count
#print axioms Setup.step_pairing
#print axioms Setup.body

end Crypto.Kzg.VerifyImpl.RISCV64.Stages
