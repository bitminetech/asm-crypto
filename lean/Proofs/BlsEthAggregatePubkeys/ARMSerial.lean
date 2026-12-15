import Proofs.BlsEthAggregatePubkeys.ARMPlatform

namespace Crypto.BlsEthAggregatePubkeys.ARM64
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation runDecoded)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsG1Compress.ARM64 (Platform SerialResult platform_of_abi)

set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

def instructionBound (s : State) :=
  childBound s + (1087 + BlsG1Affine.ARM64.instructionBound) + 24

structure Completed (base : Address) (s : State) (e : List InstructionObservation) (u : State) : Prop where
  path : LinkedExecution (imageAt base) s e u
  result : Result s u
  platform : Platform s u

variable {base : Address} {s t x y u : State}

theorem successful {e} (r : Resources base s) (ok : status (list s) = 0#64)
    (h : AtCompress base s (compressEntry (runDecoded gate x)))
    (res : SerialResult (compressBase base) (compressEntry (runDecoded gate x)) u)
    (path : LinkedExecution (imageAt base) s e u) (keep : Platform (launch base s) x) :
    Completed base s (e ++ completionTrace base s) (returned (runDecoded success u)) := by
  obtain ⟨p,z⟩ := complete r ok h res path
  have platform := ((launch_platform base s).trans keep).trans (gate_platform x)
  have mid := (platform.trans (compression_platform _)).trans (platform_of_abi res.abi)
  exact ⟨p,z,(mid.trans (success_platform _)).trans (restore_platform _)⟩

def failureTrace (base : Address) (s : State) : List InstructionObservation :=
  [⟨base+44#64,base+64#64,(layoutAt s).low,(layoutAt s).low,[]⟩] ++ exitTrace base s

theorem failed {e} (r : Resources base s) (bad : status (list s) ≠ 0#64)
    (h : Aggregated base s x) (path : LinkedExecution (imageAt base) s e x)
    (keep : Platform (launch base s) x) :
    Completed base s (e ++ failureTrace base s) (returned (runDecoded gate x)) := by
  obtain ⟨step,g⟩ := rejected r h bad (path.keeps_code r.loaded)
  obtain ⟨p,z⟩ := finish r (path.append step) g
  rw [List.append_assoc] at p
  exact ⟨p,z,(((launch_platform base s).trans keep).trans (gate_platform _)).trans (restore_platform _)⟩

theorem paired_serial (r : Resources base s) (r' : Resources base t) (same : SamePublic s t) :
    ∃ x y e, Completed base s e x ∧ Completed base t e y ∧ e.length ≤ instructionBound s := by
  obtain ⟨e,x,y,xa,yb,n,a,b,pa,pb⟩ := aggregate_pair r r' same
  have stack : layoutAt s = layoutAt t := by rw [layoutAt,layoutAt,same.stack]
  have p := (launch_path r).append xa
  have q := (launch_path r').append yb
  rw [← same.stack] at q
  have start : (launchTrace base s.sp).length = 11 := rfl
  by_cases ok : status (list s) = 0#64
  · have ok' : status (list t) = 0#64 := by rw [← same.keys];exact ok
    obtain ⟨ax,h⟩ := to_compress r a ok (p.keeps_code r.loaded)
    obtain ⟨by',g⟩ := to_compress r' b ok' (q.keeps_code r'.loaded)
    rw [← stack] at by'
    have left := p.append ax
    have right := q.append by'
    let c := compressionCaller r left h
    let d := compressionCaller r' right g
    have out : s.readReg64 .x1 = t.readReg64 .x1 := same.dest
    have related : BlsG1Compress.ARM64.SamePublic (compressEntry (runDecoded gate x))
        (compressEntry (runDecoded gate y)) :=
      ⟨by rw [h.stack,g.stack,stack],by rw [h.parts.1,g.parts.1,stack],
        by rw [h.parts.2.1,g.parts.2.1,output,output,out],by rw [h.link,g.link]⟩
    obtain ⟨u,v,f,cost,up,vp,ur,vr⟩ := compression_pair c d related
    have one := successful r ok h ur (left.append (embed_compress up)) pa
    have two := successful r' ok' g vr (right.append (embed_compress vp)) pb
    have ending : completionTrace base s = completionTrace base t := by
      rw [completionTrace,completionTrace,exitTrace,exitTrace,stack,same.link]
    rw [← ending] at two
    refine ⟨_,_,_,one,two,?_⟩
    have l : (completionTrace base s).length = 9 := rfl
    have m : (acceptedTrace base (layoutAt s).low).length = 4 := rfl
    rw [List.length_append,List.length_append,List.length_append,List.length_append,start,m,l]
    unfold instructionBound
    omega
  · have bad : status (list t) ≠ 0#64 := by rw [← same.keys];exact ok
    have ending : failureTrace base s = failureTrace base t := by
      rw [failureTrace,failureTrace,exitTrace,exitTrace,stack,same.link]
    have two := failed r' bad b q pb
    rw [← ending] at two
    refine ⟨_,_,_,failed r ok a p pa,two,?_⟩
    have l : (failureTrace base s).length = 9 := rfl
    rw [List.length_append,List.length_append,start,l]
    unfold instructionBound
    omega

#print axioms paired_serial

end Crypto.BlsEthAggregatePubkeys.ARM64
