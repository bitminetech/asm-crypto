import Proofs.BlsEthAggregatePubkeys.X86Child

namespace Crypto.BlsEthAggregatePubkeys.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsSkToPk.X86_64 (widen)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Double (coordinates pointValue)
open Crypto.BlsAggregateKeys.X86_64 (cell_read)
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

variable {adx : Bool} {base : Val} {a b : Authority} {s t u v : Cpu}

abbrev Path (adx : Bool) (base : Val) (a : Authority) (s : Cpu) :=
  LinkedReplay (family adx base (index adx base s)) a

def destination (base : Val) (s : Cpu) :=
  if status (list s) = 0#64 then base+34#64 else base+52#64

structure Selected (base : Val) (s t : Cpu) : Prop where
  pc : t.rip = destination base s
  result : t.regs.get .rax = status (list s)
  stack : t.regs.get .rsp = (layoutAt s).low
  live : t.ms = none
  output : t.regs.get .rbp = s.regs.get .rsi
  value : ∀ p, BlsAggregateKeys.reference (list s) = .ok p →
    pointValue (byteView t.mem) (layoutAt s).low = coordinates p
  frame : ∀ p, ¬(layoutAt s).area.Contains p → t.mem.read p = s.mem.read p
  saved : ∀ p, (layoutAt s).savedArea.Contains p → t.mem.read p = (launch base s).mem.read p

theorem child_area (h : Launched base s t) :
    (BlsAggregateKeys.X86_64.layoutAt t).area = (layoutAt s).part 0 3000 := by
  unfold BlsAggregateKeys.X86_64.layoutAt BlsAggregateKeys.Stack.area BlsAggregateKeys.Stack.bytes
    Stack.part Stack.area Stack.bytes Crypto.HMACSHA256.stackRegion Crypto.HMACSHA256.regionSlice
  rw [h.stack]
  unfold layoutAt Stack.low
  congr 1
  bv_omega

theorem child_output (h : Launched base s t) :
    BlsAggregateKeys.X86_64.output t = (layoutAt s).part 3008 144 := by
  rw [BlsAggregateKeys.X86_64.output,h.scalar]
  exact (layoutAt s).accumulator_eq.symm

theorem selection (r : Resources adx base a s) (h : BlsAggregateKeys.X86_64.Result (launch base s) t)
    (k : Branch t u) : Selected base s u := by
  have pc := h.abi.returnPC.trans r.first.return_eq
  change t.rip = base + 29#64 at pc
  have code : t.regs.get .rax = status (list s) := by rw [h.status,r.listEq,status_eq]
  have frame (p : Val) (lo : ¬((layoutAt s).part 0 3000).Contains p)
      (hi : ¬((layoutAt s).part 3008 144).Contains p) :
      u.mem.read p = (launch base s).mem.read p := by
    rw [k.mem]
    exact cell_read (h.post.frame p (by rw [child_area r.first];exact lo)
      (by rw [child_output r.first];exact hi))
  refine ⟨?_,by rw [k.regs,code],?_,k.live,?_,?_,?_,?_⟩
  · rw [k.pc,pc,code,destination]
    split <;> rw [BitVec.add_assoc] <;> rfl
  · rw [k.regs,h.abi.stack,r.first.stack,BitVec.sub_add_cancel]
  · exact (congrArg (fun x : Regs => x.get .rbp) k.regs).trans
      ((h.abi.saved ⟨1,by decide⟩).trans r.first.output)
  · intro p ok
    have z := h.post.value p (by rw [r.listEq];exact ok)
    rw [BlsAggregateKeys.X86_64.output,r.first.scalar] at z
    rw [k.mem];exact z
  · intro p out
    exact (frame p (fun q => out (r.good.inside 0 3000 (by change _ ≤ 3208;decide) p q))
      (fun q => out (r.good.inside 3008 144 (by change _ ≤ 3208;decide) p q))).trans (r.outside p out)
  · have fits : 3160+48 ≤ (layoutAt s).bytes := by change _ ≤ 3208;decide
    exact fun p hit => frame p (fun q => r.good.separate 0 3000 _ _ (by decide) fits p ⟨q,hit⟩)
      (fun q => r.good.separate 3008 144 _ _ (by decide) fits p ⟨q,hit⟩)

def Resources.child (r : Resources adx base a s) : BlsAggregateKeys.X86_64.Session adx (aggregateBase base) :=
  ⟨launch base s,a,r.aggregate⟩

theorem Resources.to_gate (r : Resources adx base a s) {events}
    (run : r.child.path (launch base s) events t) (h : BlsAggregateKeys.X86_64.Result (launch base s) t) :
    Path adx base a s s (launchTrace s ++ events ++ gateTrace base) (execute gate t) ∧
      Selected base s (execute gate t) := by
  have start := launch_path r.pc r.live r.good r.code r.rights r.aggregateTarget r.stackWrite
  have mid : Path adx base a s (launch base s) events t :=
    embed_aggregate (widen run (fun _ z => z.1) (fun _ z => z.1) (fun _ z => z.1))
  have path := (embed_main start).append mid
  obtain ⟨last,ok⟩ := gate_segment (base := base) (t := t) (h.abi.returnPC.trans r.first.return_eq)
    h.abi.live (path.keeps_code ⟨r.rights.code,r.rights.separate⟩ r.code) r.rights
    (r.rights.code 52 (by decide +kernel)).1
  exact ⟨path.append (embed_main last),selection r h ok⟩

def childBound (adx : Bool) (s : Cpu) := (list s).length * BlsAggregateKeys.X86_64.roundBound adx + 139

theorem decision (r : Resources adx base a s) (w : Resources adx base b t) (same : SamePublic s t) :
    ∃ e x y, Path adx base a s s e x ∧ Path adx base b t t e y ∧ e.length ≤ childBound adx s + 12 ∧
      Selected base s x ∧ Selected base t y := by
  obtain ⟨e,u,v,l,k,n,p,q⟩ := BlsAggregateKeys.X86_64.paired_serial (s := r.child) (t := w.child)
    r.addition w.addition (same_aggregate r w same)
  obtain ⟨a1,a2⟩ := r.to_gate l p
  obtain ⟨b1,b2⟩ := w.to_gate k q
  rw [← launch_public r.live w.live (r.pc.trans w.pc.symm) same.stack] at b1
  refine ⟨_,_,_,a1,b1,?_,a2,b2⟩
  change e.length ≤ BlsAggregateKeys.X86_64.instructionBound adx (launch base s) at n
  rw [BlsAggregateKeys.X86_64.instructionBound,r.listEq] at n
  have len : (launchTrace s).length = 10 := by
    rw [launchTrace,List.length_append,Crypto.BlsG1Mul.Standard.X86_64.parent_trace_length]
    rw [capture_bytes,List.length_append]
    change _ + 1 = 10
    decide +kernel
  rw [List.length_append,List.length_append,len,childBound]
  change 10 + e.length + 2 ≤ _
  omega

end Crypto.BlsEthAggregatePubkeys.X86_64
