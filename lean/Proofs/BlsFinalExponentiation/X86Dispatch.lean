import Proofs.BlsFinalExponentiation.X86Replay

namespace Crypto.BlsFinalExponentiation.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64 (DataByte Event)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)
open Crypto.Keccak256 (byteLength)

structure Pointers (l : Layout) (s : Cpu) : Prop where
  dst : s.regs.get .rbx = l.result
  src : s.regs.get .rbp = l.input
  work : s.regs.get .r12 = l.work
  table : s.regs.get .r13 = l.table

theorem Pointers.address {l : Layout} {s : Cpu} (h : Pointers l s) (a : Argument) :
    s.regs.get (baseReg a) + BitVec.ofNat 64 a.offset = a.address l := by
  cases a <;> rename_i i <;> cases i <;>
    simp only [baseReg, Argument.address, Argument.base, h.src, h.dst, h.work, h.table]

private theorem arg_grants (a : Authority) (site : Site) (s : Cpu) :
    Grants a (arguments site) s := by
  rw [arguments, Site.args]
  cases site.arg2 <;> exact ⟨⟨[], rfl, by simp⟩, ⟨⟨[], rfl, by simp⟩, by
    first | trivial | exact ⟨⟨[], rfl, by simp⟩, trivial⟩⟩⟩

theorem argument_events (site : Site) {s t : Cpu} (pc : s.rip = t.rip)
    (ls : s.ms = none) (lt : t.ms = none) :
    observations (arguments site) s = observations (arguments site) t := by
  rw [arguments, Site.args]
  cases site.arg2 <;> simp (config := {decide := true}) [address, observations, observed,
    lea_reg, ls, lt, pc, Crypto.X86_64.dataAccesses]

variable [FeatureProfile]

structure Located (base : Val) (l : Layout) (st : Stage) (t : Cpu) : Prop where
  pc : t.rip = callee st.site base
  live : t.ms = none
  pointers : Pointers l t
  first : t.regs.get .rdi = st.site.arg0.address l
  middle : t.regs.get .rsi = st.site.arg1.address l
  last : ∀ a, st.site.arg2 = some a → t.regs.get .rdx = a.address l

def entered (base : Val) (st : Stage) (s : Cpu) :=
  callState st.site st.call base (callArguments st.site s)

def segmentTrace (st : Stage) (s : Cpu) : List Event :=
  observations (arguments st.site) s ++
    [((callArguments st.site s).rip, call hasADX st.site st.call, [⟨true, s.regs.get .rsp - 8#64, 8⟩])]

theorem trace_public (st : Stage) {s t : Cpu} (pc : s.rip = t.rip)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (ls : s.ms = none) (lt : t.ms = none) :
    segmentTrace st s = segmentTrace st t := by
  unfold segmentTrace
  rw [argument_events st.site pc ls lt, (prepare st.site s ls).pc, (prepare st.site t lt).pc, pc, sp]

theorem code_size : byteLength (instructions hasADX) ≥ 468 := by
  unfold instructions
  split <;> decide +kernel

theorem dispatch {start s : Cpu} {l : Layout} {st : Stage} {a : Authority}
    (ptr : Pointers l s) (live : s.ms = none) (pc : s.rip = start.rip + BitVec.ofNat 64 st.start)
    (placed : Placed start s a) (fits : st.call ≤ 458)
    (stride : st.start + argumentBytes st.site = st.call) (next : st.next = st.call + 5)
    (argsCode : checkFragment (instructions hasADX) st.start (arguments st.site) = true)
    (jump : decodeAt st.call = some (call hasADX st.site st.call))
    (target : canonical (callee st.site start.rip) = true)
    (slot : ∀ p, DataByte ⟨true,s.regs.get .rsp - 8#64,8⟩ p → canonical p = true ∧ a.writable p) :
    LinkedReplay (wrapperFamily start.rip) a s (segmentTrace st s) (entered start.rip st s) ∧
      Located start.rip l st (entered start.rip st s) ∧
      (entered start.rip st s).regs.get .rsp = s.regs.get .rsp - 8#64 ∧
      (entered start.rip st s).mem =
        s.mem.writeSize .q (s.regs.get .rsp - 8#64) (start.rip + BitVec.ofNat 64 st.next) := by
  let t := callArguments st.site s
  have e := prepare st.site s live
  have atCall : t.rip = start.rip + BitVec.ofNat 64 st.call := by
    rw [e.pc, pc, BitVec.add_assoc, ← BitVec.ofNat_add, stride]
  have active : t.ms = none := e.live.trans live
  have front : LinkedReplay (wrapperFamily start.rip) a s (observations (arguments st.site) s) t := replay_exact (scalar_ready argsCode pc (arg_grants a st.site s) active) placed
  have size : st.call + (call hasADX st.site st.call).len ≤ byteLength (instructions hasADX) := by
    change st.call + 5 ≤ _
    have bound := code_size
    omega
  have back := step_at (LinkedReplay.placed front placed) active atCall (by omega) size jump
    (.call _ rfl) (data := [⟨true, s.regs.get .rsp - 8#64, 8⟩]) (by
      change some [Crypto.ARM64.Imported.DataAccess.mk true (t.regs.get .rsp - 8#64) 8] = _
      rw [e.stack]) (by
      intro d h p hit
      obtain rfl := List.mem_singleton.mp h
      exact slot p hit)
  rw [call_effect _ _ _ _ active atCall target] at back
  refine ⟨front.append back, ⟨rfl, active, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · constructor <;> simp (config := {decide := true}) [entered, callState, Regs.get_set_ne,
      e.dst, e.left, e.work, e.table, ptr.dst, ptr.src, ptr.work, ptr.table]
  · simpa (config := {decide := true}) [entered, callState, Regs.get_set_ne] using e.src.trans (ptr.address _)
  · simpa (config := {decide := true}) [entered, callState, Regs.get_set_ne] using e.middle.trans (ptr.address _)
  · intro i found
    simpa (config := {decide := true}) [entered, callState, Regs.get_set_ne] using (e.last i found).trans (ptr.address _)
  · simp [entered, callState, Regs.get_set_same, e.stack]
  · simp only [entered, callState, e.memory, e.stack, next, resume]

end Crypto.BlsFinalExponentiation.X86_64
