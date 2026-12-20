import Proofs.KzgVerifyImpl.X86Journey

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyImpl.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsFp12Conjugate (copyWords)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {l : Layout} {a s t : Cpu} {base : Val} {k : Stack}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.KzgVerifyImpl.Image

variable {arg : Input} {b : Cpu} {fast : Bool} {auth right : Authority}

open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
variable [FeatureProfile]

variable (p : Setup l arg base auth a) (q : Setup l arg base auth b) (same : Same a b)
include p q same

theorem Setup.step_negY :
    Step l arg base auth a b (some .start) (some .negY) (7 + 64) := by
  intro s t h r
  change At l arg base a s .start at h
  change At l arg base b t .start at r
  obtain ⟨e,n,i,j⟩ := launch_pair p.entry q.entry .negY h r same.sp
  have x := At.launch (site := .negY) p.entry h
  have y := At.launch (site := .negY) q.entry r
  obtain ⟨z,m,rx,ry,hu,hv⟩ := neg_pair (late := false) p.entry q.entry x y
    (p.negY x) (q.negY y) same.sp
  exact ⟨e ++ z,_,_,by rw [List.length_append];exact Nat.add_le_add n m,
    .append (.wrapper i) (.neg rx),
    .append (.wrapper j) (.neg ry),hu,hv⟩

theorem Setup.step_canonY :
    Step l arg base auth a b (some .negY) (some .canonY) (7 + Crypto.Kzg.G1Fft.X86_64.Session.Canonical.cost) := by
  intro s t h r
  change At l arg base a s .negY at h
  change At l arg base b t .negY at r
  obtain ⟨e,n,i,j⟩ := launch_pair p.entry q.entry .canonY h r same.sp
  have x := At.launch (site := .canonY) p.entry h
  have y := At.launch (site := .canonY) q.entry r
  obtain ⟨z,u,v,m,rx,ry,hu,hv⟩ := canon_pair (late := false) p.entry q.entry x y
    (p.canonY x) (q.canonY y) same.sp
  exact ⟨e ++ z,u,v,by rw [List.length_append];exact Nat.add_le_add n m,
    .append (.wrapper i) (.canon (v := canonCall p.entry x (p.canonY x)) rfl rfl rx),
    .append (.wrapper j) (.canon (v := canonCall q.entry y (q.canonY y)) rfl rfl ry),hu,hv⟩

theorem Setup.step_genP :
    Step l arg base auth a b (some .canonY) (some .genP) 302 := by
  intro s t h r
  change At l arg base a s .canonY at h
  change At l arg base b t .canonY at r
  obtain ⟨e,u,v,n,x,y,hu,hv⟩ := generator_pair p.entry q.entry p.materials q.materials h r same.sp
  exact ⟨e,u,v,n,
    .wrapper x,.wrapper y,hu,hv⟩

theorem Setup.step_mulP :
    Step l arg base auth a b (some .genP) (some .mulP) (7 + mulPCost hasADX) := by
  intro s t h r
  change At l arg base a s .genP at h
  change At l arg base b t .genP at r
  obtain ⟨e,n,i,j⟩ := launch_pair p.entry q.entry .mulP h r same.sp
  have x := At.launch (site := .mulP) p.entry h
  have y := At.launch (site := .mulP) q.entry r
  obtain ⟨z,u,v,m,rx,ry,hu,hv⟩ := mulP_pair p.entry q.entry x y
    (p.mulP x) (q.mulP y) same.sp
  exact ⟨e ++ z,u,v,by rw [List.length_append];exact Nat.add_le_add n m,
    .append (.wrapper i) (.mulP rx),
    .append (.wrapper j) (.mulP ry),hu,hv⟩

theorem Setup.step_addP :
    Step l arg base auth a b (some .mulP) (some .addP) (7 + addPCost hasADX) := by
  intro s t h r
  change At l arg base a s .mulP at h
  change At l arg base b t .mulP at r
  obtain ⟨e,n,i,j⟩ := launch_pair p.entry q.entry .addP h r same.sp
  have x := At.launch (site := .addP) p.entry h
  have y := At.launch (site := .addP) q.entry r
  obtain ⟨z,u,v,m,rx,ry,hu,hv⟩ := addP_pair p.entry q.entry x y
    (p.addP x) (q.addP y) same.sp
  exact ⟨e ++ z,u,v,by rw [List.length_append];exact Nat.add_le_add n m,
    .append (.wrapper i) (.addP rx),
    .append (.wrapper j) (.addP ry),hu,hv⟩

theorem Setup.step_genH :
    Step l arg base auth a b (some .addP) (some .genH) 328 := by
  intro s t h r
  change At l arg base a s .addP at h
  change At l arg base b t .addP at r
  obtain ⟨e,u,v,n,x,y,hu,hv⟩ := genH_pair p.entry q.entry p.materials q.materials p.pad h r same.sp
  exact ⟨e,u,v,n,
    .wrapper x,.wrapper y,hu,hv⟩

theorem Setup.step_negH :
    Step l arg base auth a b (some .genH) (some .negH) (7 + 97) := by
  intro s t h r
  change At l arg base a s .genH at h
  change At l arg base b t .genH at r
  obtain ⟨e,n,i,j⟩ := launch_pair p.entry q.entry .negH h r same.sp
  have x := At.launch (site := .negH) p.entry h
  have y := At.launch (site := .negH) q.entry r
  obtain ⟨z,u,v,m,rx,ry,hu,hv⟩ := flip_pair p.entry q.entry p.materials q.materials x y
    (p.negH x) (q.negH y) same.sp
  exact ⟨e ++ z,u,v,by rw [List.length_append];exact Nat.add_le_add n m,
    .append (.wrapper i) (.flip rx),
    .append (.wrapper j) (.flip ry),hu,hv⟩

theorem Setup.step_copy :
    Step l arg base auth a b (some .negH) (some .copy) 151 := by
  intro s t h r
  change At l arg base a s .negH at h
  change At l arg base b t .negH at r
  obtain ⟨e,u,v,n,x,y,hu,hv⟩ := copy_pair p.entry q.entry p.materials q.materials h r same.sp
  exact ⟨e,u,v,n,
    .wrapper x,.wrapper y,hu,hv⟩

theorem Setup.step_negZ :
    Step l arg base auth a b (some .copy) (some .negZ) (7 + 64) := by
  intro s t h r
  change At l arg base a s .copy at h
  change At l arg base b t .copy at r
  obtain ⟨e,n,i,j⟩ := launch_pair p.entry q.entry .negZ h r same.sp
  have x := At.launch (site := .negZ) p.entry h
  have y := At.launch (site := .negZ) q.entry r
  obtain ⟨z,m,rx,ry,hu,hv⟩ := neg_pair (late := true) p.entry q.entry x y
    (p.negZ x) (q.negZ y) same.sp
  exact ⟨e ++ z,_,_,by rw [List.length_append];exact Nat.add_le_add n m,
    .append (.wrapper i) (.neg rx),
    .append (.wrapper j) (.neg ry),hu,hv⟩

theorem Setup.step_canonZ :
    Step l arg base auth a b (some .negZ) (some .canonZ) (7 + Crypto.Kzg.G1Fft.X86_64.Session.Canonical.cost) := by
  intro s t h r
  change At l arg base a s .negZ at h
  change At l arg base b t .negZ at r
  obtain ⟨e,n,i,j⟩ := launch_pair p.entry q.entry .canonZ h r same.sp
  have x := At.launch (site := .canonZ) p.entry h
  have y := At.launch (site := .canonZ) q.entry r
  obtain ⟨z,u,v,m,rx,ry,hu,hv⟩ := canon_pair (late := true) p.entry q.entry x y
    (p.canonZ x) (q.canonZ y) same.sp
  exact ⟨e ++ z,u,v,by rw [List.length_append];exact Nat.add_le_add n m,
    .append (.wrapper i) (.canon (v := canonCall p.entry x (p.canonZ x)) rfl rfl rx),
    .append (.wrapper j) (.canon (v := canonCall q.entry y (q.canonZ y)) rfl rfl ry),hu,hv⟩

theorem Setup.step_genQ :
    Step l arg base auth a b (some .canonZ) (some .genQ) 328 := by
  intro s t h r
  change At l arg base a s .canonZ at h
  change At l arg base b t .canonZ at r
  obtain ⟨e,u,v,n,x,y,hu,hv⟩ := genQ_pair p.entry q.entry p.materials q.materials p.pad h r same.sp
  exact ⟨e,u,v,n,
    .wrapper x,.wrapper y,hu,hv⟩

theorem Setup.step_mulQ :
    Step l arg base auth a b (some .genQ) (some .mulQ) (7 + Crypto.BlsG2Mul.Standard.X86_64.stepsBound) := by
  intro s t h r
  change At l arg base a s .genQ at h
  change At l arg base b t .genQ at r
  obtain ⟨e,n,i,j⟩ := launch_pair p.entry q.entry .mulQ h r same.sp
  have x := At.launch (site := .mulQ) p.entry h
  have y := At.launch (site := .mulQ) q.entry r
  obtain ⟨z,u,v,m,rx,ry,hu,hv⟩ := mulQ_pair p.entry q.entry x y
    (p.mulQ x) (q.mulQ y) same.sp
  exact ⟨e ++ z,u,v,by rw [List.length_append];exact Nat.add_le_add n m,
    .append (.wrapper i) (.mulQ rx),
    .append (.wrapper j) (.mulQ ry),hu,hv⟩

theorem Setup.step_addQ :
    Step l arg base auth a b (some .mulQ) (some .addQ) (7 + Crypto.BlsG2Add.X86_64.traceBound) := by
  intro s t h r
  change At l arg base a s .mulQ at h
  change At l arg base b t .mulQ at r
  obtain ⟨e,n,i,j⟩ := launch_pair p.entry q.entry .addQ h r same.sp
  have x := At.launch (site := .addQ) p.entry h
  have y := At.launch (site := .addQ) q.entry r
  obtain ⟨z,u,v,m,rx,ry,hu,hv⟩ := addQ_pair p.entry q.entry x y
    (p.addQ x) (q.addQ y) same.sp
  exact ⟨e ++ z,u,v,by rw [List.length_append];exact Nat.add_le_add n m,
    .append (.wrapper i) (.addQ x.regs.pc rx),
    .append (.wrapper j) (.addQ y.regs.pc ry),hu,hv⟩

theorem Setup.step_count :
    Step l arg base auth a b (some .addQ) (some .count) 2 := by
  intro s t h r
  change At l arg base a s .addQ at h
  change At l arg base b t .addQ at r
  obtain ⟨e,u,v,n,x,y,hu,hv⟩ := publish_pair p.entry q.entry h r same.sp
  exact ⟨e,u,v,n,
    .wrapper x,.wrapper y,hu,hv⟩

theorem Setup.step_pairing :
    Step l arg base auth a b (some .count) none (7 + Crypto.BlsPairingCheck.X86_64.instructionBound 2) := by
  intro s t h r
  change At l arg base a s .count at h
  change At l arg base b t .count at r
  obtain ⟨e,n,i,j⟩ := launch_pair p.entry q.entry .pairing h r same.sp
  have x := At.launch (site := .pairing) p.entry h
  have y := At.launch (site := .pairing) q.entry r
  obtain ⟨z,u,v,m,rx,ry,o,w,hu,hv⟩ := pairing_pair p.entry q.entry x y
    (p.pairing x) (q.pairing y) same.sp
  exact ⟨e ++ z,u,v,by rw [List.length_append];exact Nat.add_le_add n m,
    .append (.wrapper i) (.pairing x.regs.pc rx o),
    .append (.wrapper j) (.pairing y.regs.pc ry w),hu,hv⟩

noncomputable def bodyBound : Nat :=
  (7 + 64) +
  (7 + Crypto.Kzg.G1Fft.X86_64.Session.Canonical.cost) +
  302 +
  (7 + mulPCost hasADX) +
  (7 + addPCost hasADX) +
  328 +
  (7 + 97) +
  151 +
  (7 + 64) +
  (7 + Crypto.Kzg.G1Fft.X86_64.Session.Canonical.cost) +
  328 +
  (7 + Crypto.BlsG2Mul.Standard.X86_64.stepsBound) +
  (7 + Crypto.BlsG2Add.X86_64.traceBound) +
  2 +
  (7 + Crypto.BlsPairingCheck.X86_64.instructionBound 2)

theorem Setup.body : Step l arg base auth a b (some .start) none bodyBound := by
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

end Crypto.Kzg.VerifyImpl.X86_64.Stages
