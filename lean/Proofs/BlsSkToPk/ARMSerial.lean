import Proofs.BlsSkToPk.ARMPlatform

namespace Crypto.BlsSkToPk.ARM64
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation runDecoded)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsG1Compress.ARM64 (Platform SerialResult platform_of_abi)
open Crypto.BlsG1Mul.ARM64.Standard (stepsBound)
set_option maxRecDepth 21000
set_option maxHeartbeats 6000000

structure SamePublic (s t : State) : Prop where
  stack : s.sp = t.sp
  input : s.readReg64 .x0 = t.readReg64 .x0
  output : s.readReg64 .x1 = t.readReg64 .x1
  link : s.readReg64 .lr = t.readReg64 .lr
  decision : status (key s) = status (key t)

def instructionBound : Nat := stepsBound + 1087 + BlsG1Affine.ARM64.instructionBound + 76

structure Completed (base : Address) (s : State) (e : List InstructionObservation) (u : State) : Prop where
  path : LinkedExecution (imageAt base) s e u
  result : Result s u
  platform : Platform s u

variable {base : Address} {s t x y u : State}

theorem successful (r : Resources base s) (ok : accepted (key s) = true)
    (h : AtCompress base s (compressEntry x)) (res : SerialResult (compressBase base) (compressEntry x) u)
    {e} (path : LinkedExecution (imageAt base) s e u)
    (keep : Platform (mulEntry base s) x) :
    Completed base s (e ++ completionTrace base s) (returned (runDecoded success u)) := by
  obtain ⟨p,z⟩ := complete r ok h res path
  have platform := (launch_platform base s).trans keep
  have mid := (platform.trans (compression_platform x)).trans (platform_of_abi res.abi)
  exact ⟨p,z,(mid.trans (success_platform _)).trans (restore_platform _)⟩

theorem success_length (base : Address) (s : State) (ok : accepted (key s) = true) :
    (mulTrace base s).length = 64 ∧ (compressTrace base (layoutAt s).low).length = 3 ∧
    (completionTrace base s).length = 9 := by
  unfold mulTrace decisionTrace parseTrace
  rw [ok]
  exact ⟨rfl,rfl,rfl⟩

theorem accepted_pair (r : Resources base s) (r' : Resources base t) (same : SamePublic s t)
    (ok : accepted (key s) = true) (ok' : accepted (key t) = true) :
    ∃ x y e, Completed base s e x ∧ Completed base t e y ∧ e.length ≤ instructionBound := by
  obtain ⟨x,y,e,len,p,q,a,b,pa,pb⟩ := multiply_pair r r' same.stack same.input ok ok'
  obtain ⟨ax,h⟩ := to_compress r a ok (p.keeps_code r.loaded)
  obtain ⟨by',g⟩ := to_compress r' b ok' (q.keeps_code r'.loaded)
  have stack : layoutAt s = layoutAt t := by rw [layoutAt,layoutAt,same.stack]
  rw [← stack] at by'
  have left := p.append ax
  have right := q.append by'
  let c := compressionCaller r ok left h
  let d := compressionCaller r' ok' right g
  have related : BlsG1Compress.ARM64.SamePublic (compressEntry x) (compressEntry y) :=
    ⟨by rw [h.stack,g.stack,stack],by rw [h.parts.1,g.parts.1,stack],
      by rw [h.parts.2.1,g.parts.2.1,output,output,same.output],by rw [h.link,g.link]⟩
  obtain ⟨u,v,f,cost,up,vp,ur,vr⟩ := compression_pair c d related
  have one := successful r ok h ur (left.append (embed_compress up)) pa
  have two := successful r' ok' g vr (right.append (embed_compress vp)) pb
  have ending : completionTrace base s = completionTrace base t := by
    rw [completionTrace,completionTrace,exitTrace,exitTrace,stack,same.link]
  rw [← ending] at two
  refine ⟨_,_,_,one,two,?_⟩
  obtain ⟨m,n,l⟩ := success_length base s ok
  simp only [List.length_append,len,m,n,l,instructionBound]
  omega

theorem failed (r : Resources base s) (bad : accepted (key s) = false) :
    Completed base s (decisionTrace base s ++ exitTrace base s) (returned (decided base s)) := by
  obtain ⟨p,z⟩ := finish r (gate_path r).1 (rejected r (selected r) bad)
  exact ⟨p,z,(decision_platform base s).trans (restore_platform _)⟩

theorem paired_serial (r : Resources base s) (r' : Resources base t) (same : SamePublic s t) :
    ∃ x y e, Completed base s e x ∧ Completed base t e y ∧ e.length ≤ instructionBound := by
  have test := public_decision same.decision
  cases ok : accepted (key s) with
  | true => exact accepted_pair r r' same ok (test.symm.trans ok)
  | false =>
    have stack : layoutAt s = layoutAt t := by rw [layoutAt,layoutAt,same.stack]
    have obs : decisionTrace base s ++ exitTrace base s = decisionTrace base t ++ exitTrace base t := by
      simp only [decisionTrace,parseTrace,exitTrace,same.stack,stack,same.input,same.link,test]
    have right := failed r' (test.symm.trans ok)
    rw [← obs] at right
    refine ⟨_,_,_,failed r ok,right,?_⟩
    have count : (decisionTrace base s ++ exitTrace base s).length = 42 := by
      unfold decisionTrace parseTrace
      rw [ok]
      rfl
    rw [count,instructionBound]
    omega

end Crypto.BlsSkToPk.ARM64
