import Proofs.BlsG2Compress.X86Output

namespace Crypto.BlsG2Compress.X86_64

local instance : Crypto.BlsG2Affine.X86_64.FeatureProfile := ⟨false⟩

open X86 Crypto.Baseline
open Crypto.X86_64 (Event ReportedAccess)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256 (regionSlice_inside)
open Crypto.BlsG2Compress (outputBytes)
open Crypto.ARM64.Imported (caller_region_contains_offset)

local notation "AffinePath" => Crypto.BlsG2Affine.X86_64.Path
local notation "AffineScheduled" => Crypto.BlsG2Affine.X86_64.ScheduledPath

def instructionBound : Nat := head.length + 12 + Crypto.BlsG2Affine.X86_64.instructionBound +
  2*Crypto.BlsFpToBytes.X86_64.StandardCall.stepBound + Crypto.BlsFp2SignBit.X86_64.StandardCall.stepBound + emit.length + finish.length

structure Serial {base : Val} (c : Invocation base) (mid out : Cpu) (core rest : List Event) : Prop where
  affine : AffinePath (affineCall c).cpu (affineCall c).authority (affineCall c).cpu core mid
  leaf : LinkedReplay (leaves base) c.authority mid rest out
  result : Result c out
  unchanged : ∀ p, ¬(scope base c.cpu).exclusive p → out.mem.read p = c.cpu.mem.read p

private theorem frame_unchanged {base : Val} (c : Invocation base) {mid t : Cpu} {events}
    (affine : AfterAffine c mid) (leaf : LinkedReplay (leaves base) c.authority mid events t) (p : Val)
    (away : ¬(scope base c.cpu).exclusive p) : t.mem.read p = c.cpu.mem.read p := by
  have tail := leaf.keeps_unwritable p (fun wrote => away (c.permissions.write p wrote))
  have mid := affine.unchanged p (fun h => away (.inr
    (regionSlice_inside _ 0 1712 (frame_valid c) (by decide : 0+1712 ≤ 1784) p h)))
  have front := (affine_prefix c).keeps_unwritable p (fun wrote => away (c.permissions.write p wrote))
  exact tail.trans (mid.trans front)

set_option maxRecDepth 23000 in
set_option maxHeartbeats 6800000 in
private theorem serial_result {base : Val} (c : Invocation base) {mid s : Cpu} {core rest}
    (run : AffinePath (affineCall c).cpu (affineCall c).authority (affineCall c).cpu core mid)
    (aff : AfterAffine c mid) (leaf : LinkedReplay (leaves base) c.authority mid rest s)
    (body : BodyResult c s) :
    Serial c mid (execute finish (execute emit s)) core (rest ++ tailEvents s) := by
  obtain ⟨tail, bytes, ret⟩ := serial_tail c body
  have whole := leaf.append tail
  refine ⟨run,whole,⟨bytes,ret.status,ret.pc,ret.stack,ret.saved,?_,ret.live,
    fun p _ outside => frame_unchanged c aff whole p outside⟩, frame_unchanged c aff whole⟩
  exact whole.keeps_platform.trans (aff.platform.trans (affine_prefix c).keeps_platform)

set_option maxRecDepth 23000 in
set_option maxHeartbeats 7000000 in
theorem complete_pair {base : Val} (a b : Invocation base) (same : SamePublic a.cpu b.cpu) :
    ∃ midA midB outA outB core rest,
      ((affineTrace base a.cpu ++ core) ++ rest).length ≤ instructionBound ∧
      Serial a midA outA core rest ∧ Serial b midB outB core rest := by
  obtain ⟨u,v,mid,midBound,affA,affB,retA,retB⟩ := affine_pair a b same
  have afterA := affine_result a retA
  have afterB := affine_result b retB
  obtain ⟨x,y,trace,bound,left,right,bodyA,bodyB⟩ := body_pair a b same afterA afterB
  have endA := serial_result a affA afterA left bodyA
  have endB := serial_result b affB afterB right bodyB
  rw [← tail_public same bodyA bodyB] at endB
  have count (ops : List Instr) (s : Cpu) : (wrapperEvents ops s).length = ops.length := by
    induction ops generalizing s with
    | nil => rfl
    | cons i tail ih => simp only [wrapperEvents,List.length_cons,ih]
  refine ⟨_,_,_,_,_,_,?_,endA,endB⟩
  simp only [affineTrace,tailEvents,instructionBound,List.length_append,List.length_singleton,count]
  have callCount : Callee.affine.arguments.length = 2 := rfl
  omega

def Invocation.Environment {base : Val} (c : Invocation base) := Crypto.X86_64.Environment (scope base c.cpu)

def Scheduled {base : Val} {c : Invocation base} (env : c.Environment) (events : List Event) (out : Cpu) : Prop :=
  ∃ (middle affineOut : Cpu) (core rest : List Event),
    LinkedSchedule (family base) c.authority env 0 c.cpu (affineTrace base c.cpu) middle ∧
    AffineScheduled (affineCall c).cpu (affineCall c).authority env (affineTrace base c.cpu).length middle core affineOut ∧
    LinkedSchedule (leaves base) c.authority env ((affineTrace base c.cpu).length + core.length) affineOut rest out ∧
    events = (affineTrace base c.cpu ++ core) ++ rest

private theorem bytes_agree {base : Val} (c : Invocation base) {s : Cpu} {m : Mem}
    (held : KeepsBorrowed (scope base c.cpu) s.mem.read m.read) :
    outputBytes (Crypto.X86_64.byteView m) (output c.cpu).base =
      outputBytes (Crypto.X86_64.byteView s.mem) (output c.cpu).base := by
  apply Vector.ext
  intro i fits
  simp only [outputBytes,Vector.getElem_ofFn,Crypto.X86_64.byteView_read]
  exact congrArg UInt8.ofBitVec (held _ (.inr (.inl (caller_region_contains_offset _ c.validOutput i fits))))

set_option maxRecDepth 21000 in
set_option maxHeartbeats 6900000 in
theorem realize {base : Val} (c : Invocation base) (env : c.Environment) {mid out : Cpu} {core rest}
    (serial : Serial c mid out core rest) :
    ∃ actual, Scheduled env ((affineTrace base c.cpu ++ core) ++ rest) actual ∧ Result c actual ∧
      ∀ e ∈ (affineTrace base c.cpu ++ core) ++ rest, CallAccess (scope base c.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  obtain ⟨m,n,front,affine,related⟩ := schedule_affine serial.affine env 0 c.cpu.mem (fun _ _ => rfl)
  have initial : ({c.cpu with mem := c.cpu.mem} : Cpu) = c.cpu := by cases c.cpu; rfl
  rw [initial] at front
  have text (i : LeafImage) (offset : Nat) (inside : offset < Crypto.Keccak256.byteLength ((leaves base).bytes i)) :
      (scope base c.cpu).protected ((leaves base).address i + BitVec.ofNat 64 offset) := by
    cases i with
    | wrapper => exact code_held c .wrapper offset inside
    | toBytes i => exact code_held c (.toBytes i) offset inside
    | signBit i => exact code_held c (.sign i) offset inside
  obtain ⟨o,tail,held⟩ := serial.leaf.scheduled env c.permissions text
    ((affineTrace base c.cpu).length + core.length) n related
  have old := serial.result
  refine ⟨_,⟨_,_,core,rest,front,?_,tail,rfl⟩,⟨(bytes_agree c held).trans old.bytes,
    old.status,old.returns,old.stackValue,old.saved,old.platform,old.live,?_⟩,?_⟩
  · simpa only [Nat.zero_add] using affine
  · intro p heldByte exterior
    exact (held p heldByte).trans (old.frame p heldByte exterior)
  · intro e present
    rcases List.mem_append.mp present with first | last
    · rcases List.mem_append.mp first with head | core
      · exact (affine_prefix c).borrowed_accesses c.permissions e head
      · exact serial.affine.rights (affine_under_parent c) e core
    · exact serial.leaf.borrowed_accesses c.permissions e last

end Crypto.BlsG2Compress.X86_64
