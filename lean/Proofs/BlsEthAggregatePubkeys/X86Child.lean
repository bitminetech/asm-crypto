import Proofs.BlsEthAggregatePubkeys.X86Resources

namespace Crypto.BlsEthAggregatePubkeys.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace entrySaved observes_eq)
open Crypto.Poly1305.X86_64 (CodeAuthority DataGrants)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (savedBase pushedMemory frame_saved_outside frame_saved_memory store64_outside)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.BlsG1Double (coordinates pointValue)
open Crypto.BlsAggregateKeys.X86_64 (cell_read)
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

variable {adx : Bool} {base : Val} {a b : Authority} {s t u v : Cpu}

structure SamePublic (s t : Cpu) : Prop where
  stack : s.regs.get .rsp = t.regs.get .rsp
  input : s.regs.get .rdi = t.regs.get .rdi
  output : s.regs.get .rsi = t.regs.get .rsi
  layout : header s = header t
  keys : list s = list t
  link : s.mem.readSize .q (s.regs.get .rsp) = t.mem.readSize .q (t.regs.get .rsp)

theorem Resources.first (r : Resources adx base a s) : Launched base s (launch base s) :=
  launch_effect base s r.live

theorem Launched.return_eq (h : Launched base s t) :
    t.mem.readSize .q (t.regs.get .rsp) = Child.aggregate.link base := by
  rw [h.memory,h.stack,readSize_writeSize_q]

theorem Resources.outside (r : Resources adx base a s) (p : Val)
    (out : ¬(layoutAt s).area.Contains p) : (launch base s).mem.read p = s.mem.read p := by
  have g := r.good
  have fit : 3000+8 ≤ (layoutAt s).bytes := by change _ ≤ 3208;decide
  have away := caller_outside_delta _ (g.extent _ _ fit) p (fun hit => out (g.inside _ _ fit p hit))
  change (linkSlot s).bytes ≤ (p-(linkSlot s).base).toNat at away
  rw [link_eq] at away
  rw [r.first.memory,store64_outside _ _ _ _ away]
  have save : 3160+48 ≤ (layoutAt s).bytes := by change _ ≤ 3208;decide
  have d := caller_outside_delta _ (g.extent _ _ save) p (fun hit => out (g.inside _ _ save p hit))
  change (layoutAt s).savedArea.bytes ≤ (p-(layoutAt s).savedArea.base).toNat at d
  have eq : (layoutAt s).savedArea = entrySaved s := g.saved_eq
  rw [eq] at d
  have same := frame_saved_outside .entry s p d
  rw [frame_saved_memory] at same
  exact same

theorem Resources.inputEq (r : Resources adx base a s) (p : Val) (hit : (header s).region.Contains p) :
    (byteView (launch base s).mem).cells p = (byteView s.mem).cells p := by
  simp only [byteView,Arm64.Memory.ofFn,r.outside p (fun w => r.stackAway p w (.inr (.inr (.inl hit))))]

theorem Resources.headerEq (r : Resources adx base a s) :
    BlsAggregateKeys.X86_64.header (launch base s) = header s := by
  unfold BlsAggregateKeys.X86_64.header BlsAggregateKeys.X86_64.listBase
  rw [r.first.input]
  exact r.inputValid.read_eq r.inputEq

theorem Resources.listEq (r : Resources adx base a s) :
    BlsAggregateKeys.X86_64.list (launch base s) = list s := by
  rw [BlsAggregateKeys.X86_64.list,r.headerEq]
  exact r.inputValid.keys_eq r.inputEq

theorem same_aggregate (r : Resources adx base a s) (w : Resources adx base b t) (same : SamePublic s t) :
    BlsAggregateKeys.X86_64.Public (launch base s) (launch base t) := by
  have sp : (layoutAt s).low = (layoutAt t).low := by rw [layoutAt,layoutAt,same.stack]
  exact ⟨by rw [r.first.stack,w.first.stack,sp],r.first.input.trans (same.input.trans w.first.input.symm),
    r.first.scalar.trans (sp.trans w.first.scalar.symm),r.headerEq.trans (same.layout.trans w.headerEq.symm),
    r.listEq.trans (same.keys.trans w.listEq.symm),r.first.return_eq.trans w.first.return_eq.symm⟩

def launchTrace (s : Cpu) := parentTrace capture s ++ Child.aggregate.events (execute capture s)

theorem launch_public (live : s.ms = none) (live' : t.ms = none) (pc : s.rip = t.rip)
    (sp : s.regs.get .rsp = t.regs.get .rsp) : launchTrace s = launchTrace t := by
  have h := capture_effect s live
  have k := capture_effect t live'
  rw [launchTrace,launchTrace,capture_public s t live live' pc sp,Child.events,Child.events,
    h.stack,k.stack,h.pc,k.pc,pc,sp]

theorem launch_path (pc : s.rip = base) (live : s.ms = none)
    (good : (layoutAt s).Good)
    (code : loaded instructions base s) (rights : CodeAuthority instructions base a)
    (target : canonical (aggregateBase base) = true)
    (write : ∀ p, (layoutAt s).area.Contains p → canonical p = true ∧ a.writable p) :
    LinkedReplay (mainFamily base) a s (launchTrace s) (launch base s) := by
  have h := capture_effect s live
  have saved : (layoutAt s).savedArea = entrySaved s := good.saved_eq
  have fit : 3160+48 ≤ (layoutAt s).bytes := by change 3160+48 ≤ 3208; decide
  have data := capture_grants s a live (by rw [← saved]; exact good.extent _ _ fit)
    (by rw [← saved]; exact fun p hit => write p (good.inside _ _ fit p hit))
  have first := fragment_replay fragments.1 (by simpa using pc) code rights data h.live
  have call := Child.aggregate.replay (s := execute capture s) (base := base) (a := a)
    (by rw [h.pc,pc]; rfl) h.live target (first.keeps_code ⟨rights.code,rights.separate⟩ code) rights
  apply first.append
  apply call
  rw [h.stack]
  exact slot_write good write

def gateTrace (base : Val) : List Event :=
  [(base+29#64,⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩,[]),
   (base+32#64,⟨.jcc .ne 18#64,2⟩,[])]

theorem gate_segment (pc : t.rip = base + 29#64) (live : t.ms = none)
    (code : loaded instructions base t) (rights : CodeAuthority instructions base a)
    (target : canonical (base + 52#64) = true) :
    LinkedReplay (mainFamily base) a t (gateTrace base) (execute gate t) ∧ Branch t (execute gate t) := by
  have ok := branch t live (by rw [pc,BitVec.add_assoc]; exact target)
  have grants : DataGrants a gate t := by
    rw [gate_bytes]
    exact ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩
  have run := fragment_replay fragments.2.2.1 pc code rights grants ok.live
  have ev : parentTrace gate t = gateTrace base := by
    simp only [gate_bytes,parentTrace,observes_eq,key_test _ live,keyTested,pc,BitVec.add_assoc]
    rfl
  rw [ev] at run
  exact ⟨run,ok⟩

end Crypto.BlsEthAggregatePubkeys.X86_64
