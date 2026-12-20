import Proofs.KzgVerifyBlobKzgProof.X86CalcPrepare

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.Kzg.VerifyBlobKzgProof.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsXmd.X86_64 (rd)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {v : Input} {l : Layout} {a s t : Cpu} {base : Val} {k : Stack}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.KzgVerifyBlobKzgProof.Image

variable {b : Cpu} {fast : Bool} {auth right : Authority}


open Wrapper.Follow
variable {c : Calculation}

structure AtCalc (l : Layout) (v : Input) (base : Address) (a s : Cpu) (c : Calculation) : Prop where
  pc : s.rip = base + BitVec.ofNat 64 (callPC c)
  regs : Registers l (stack a) s false
  step : Progress l v a s
  cm : Commitment l v (memory s)
  polynomial : PolynomialAt l v (memory s)
  z : c = .evaluate → Z l v (memory s)
  header : (memory s).read64 l.temp.base = requiredHeader c
  actual : calcParameters l c s

theorem Calculate.atCalc (p : Entry l v base fast auth a) (h : Calculate l v base a s c) :
    AtCalc l v base a (arranged c s) c := by
  have w : Workspace l v := ⟨p.inputs.valid,h.step.room⟩
  have note := h.header p
  obtain ⟨trail,save⟩ := note.step p.inputs w
  exact ⟨h.at_call,h.registers,⟨h.step.room,h.step.trail.trans trail,h.step.saved.trans save⟩,
    note.commitment w h.cm,note.poly w h.poly,fun eq => note.z w (h.z eq),note.value,h.actual⟩

def calcEntered (c : Calculation) (fast : Bool) (s : Cpu) := X86.step (call c fast) s

def CalcTargets (base : Val) (fast : Bool) :=
  ∀ c, canonical (target c fast base) = true


structure CalcLaunch (l : Layout) (v : Input) (base : Address) (fast : Bool) (a s : Cpu) (c : Calculation) : Prop where
  pc : s.rip = target c fast base
  sp : s.regs.get .rsp = (stack a).child
  link : s.mem.readSize .q (s.regs.get .rsp) = base + BitVec.ofNat 64 (returnPC c)
  actual : calcParameters l c s
  step : Progress l v a s
  cm : Commitment l v (memory s)
  polynomial : PolynomialAt l v (memory s)
  z : c = .evaluate → Z l v (memory s)
  header : (memory s).read64 l.temp.base = requiredHeader c
  settings : s.regs.get .rbx = l.settings
  blob : s.regs.get .rbp = l.blob
  commitment : s.regs.get .r12 = l.commitment
  proof : s.regs.get .r13 = l.proof
  valid : s.regs.get .r15 = l.valid
  poly : s.regs.get .r14 = l.poly.base
  live : s.ms = none

theorem AtCalc.launch (p : Entry l v base fast auth a) (h : AtCalc l v base a s c)
    (targets : CalcTargets base fast) : CalcLaunch l v base fast a (calcEntered c fast s) c := by
  let u := calcEntered c fast s
  have addr : s.regs.get .rsp - 8#64 = (stack a).child := by rw [h.regs.sp]; rfl
  have calcEntered_eq := Wrapper.Follow.call_effect fast c s h.pc h.regs.live (targets c)
  have eq : u.regs = s.regs.set .rsp (stack a).child := by
    unfold u calcEntered
    rw [calcEntered_eq,addr]
  have push : u.mem = s.mem.writeSize .q (stack a).child (base + BitVec.ofNat 64 (returnPC c)) := by
    unfold u calcEntered
    rw [calcEntered_eq,addr,(Wrapper.Follow.call_offsets c).1]
  have stackEq : u.regs.get .rsp = (stack a).child := by rw [eq,Regs.get_set_same]
  have changed : memory u = (memory s).write64 (stack a).child (base + BitVec.ofNat 64 (returnPC c)) := by
    unfold memory
    rw [push,Crypto.X86_64.byteView_write64]
  have outside : ∀ x, ¬(stack a).returnSlot.Contains x → (memory u).cells x = (memory s).cells x := by
    rw [changed]
    exact BlsPairingCheck.outside_store _ _ (VerifyImpl.return_valid p.inputs.room)
  have ac : Retained (memory s) (memory u) := by rw [changed];exact .store _ _ _
  have w : Workspace l v := ⟨p.inputs.valid,h.step.room⟩
  have scratch : Unchanged (memory s) (memory u) (l.scratch v) :=
    fun x hit => outside x (fun link => p.inputs.scratch x ⟨Stack.link_in p.inputs.room x link,hit⟩)
  have slot (i : VerifyImpl.Slot) : Unchanged (memory s) (memory u) (l.worker.slot i) :=
    fun x hit => scratch x (p.inputs.valid.area_in h.step.room x (w.worker.inside i x hit))
  have cap : (memory u).read64 l.temp.base = requiredHeader c := by
    refine Eq.trans (Crypto.HMACSHA256.ARM64.read64_eq_of_cells _ ?_) h.header
    intro j
    exact scratch _ (w.temp_in _ (Crypto.ARM64.Imported.caller_region_contains_offset _ w.temp _
      (Nat.lt_trans j.isLt (by change 8 < 393216;decide))))
  have trail := Trail.stack p.inputs ac (fun x out => outside x fun hit => out (Stack.link_in p.inputs.room x hit))
  change CalcLaunch l v base fast a u c
  refine ⟨?_,stackEq,?_,?_,⟨h.step.room,h.step.trail.trans trail,h.step.saved.trans
    (fun x hit => outside x fun z => Stack.link_local p.inputs.room x ⟨z,hit⟩)⟩,
    h.cm.same w (slot .commitment),h.polynomial.keep w (fun x hit => scratch x (w.poly_in x hit)),
    fun e => (h.z e).same w (slot .z),cap,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold u calcEntered;rw [calcEntered_eq]
  · rw [push,stackEq,Crypto.X86_64.read64_write64]
  · have r := h.actual
    cases c <;> simpa (config := {decide := true}) [calcParameters,eq,Regs.get_set_ne] using r
  · rw [eq];exact h.regs.settings
  · rw [eq];exact h.regs.blob
  · rw [eq];exact h.regs.commitment
  · rw [eq];exact h.regs.proof
  · rw [eq];exact h.regs.valid
  · rw [eq];exact h.regs.work
  · unfold u calcEntered;rw [calcEntered_eq];exact h.regs.live

#print axioms Calculate.atCalc
#print axioms AtCalc.launch

end Crypto.Kzg.VerifyBlobKzgProof.X86_64.Stages
