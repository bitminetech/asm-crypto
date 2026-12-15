import Proofs.BlsSkToPk.X86Restore

namespace Crypto.BlsSkToPk.X86_64
open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView savedReg)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Mul.Standard.X86_64 (entrySaved parentTrace)
open Crypto.HMACSHA256.X86_64 (pushedMemory savedBase store64_outside)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta read8_of_cell)
open Crypto.BlsFpMul.X86_64 (readLimbs)
set_option maxRecDepth 20000
set_option maxHeartbeats 320000

structure Post (s : Cpu) (m : Mem) : Prop where
  value : ∀ bytes, reference (key s) = some bytes → (readLimbs m (output s).base).bytes = bytes
  failure : status (key s) ≠ 0#64 → ∀ p, (output s).Contains p → m.read p = s.mem.read p

structure Result (s t : Cpu) : Prop where
  status : t.regs.get .rax = BlsSkToPk.status (key s)
  post : Post s t.mem
  pc : t.rip = s.mem.readSize .q (s.regs.get .rsp)
  stack : t.regs.get .rsp = s.regs.get .rsp+8#64
  saved : ∀ i : Fin 6, t.regs.get (savedReg i) = s.regs.get (savedReg i)
  live : t.ms = none

structure Exit (base : Val) (s t : Cpu) : Prop where
  pc : t.rip = base+333#64
  stack : t.regs.get .rsp = (layoutAt s).low
  live : t.ms = none
  result : t.regs.get .rax = status (key s)
  post : Post s t.mem
  saved : ∀ p, (layoutAt s).savedArea.Contains p → t.mem.read p = (launch base s).mem.read p

variable {base : Val} {s t u : Cpu} {a : Authority}

theorem ready (r : Prefix base a s) (h : Exit base s t)
    (target : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true)
    (link : t.mem.readSize .q (s.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp)) : ReturnReady s t := by
  have g := r.parser.space
  have eq : (layoutAt s).savedArea = entrySaved s := g.saved_eq
  have fit : 2216+48 ≤ (layoutAt s).bytes := by change _ ≤ 2264;decide
  refine ⟨h.stack,h.live,target,link,by rw [← eq];exact g.extent _ _ fit,?_⟩
  intro p hit
  rw [← eq] at hit
  rw [h.saved p hit,(launch_effect base s r.live).memory]
  have delta := caller_outside_delta _ (g.extent 1880 8 (by change _ ≤ 2264;decide)) p
    (fun z => g.separate 1880 8 _ _ (by decide) fit p ⟨z,hit⟩)
  change (linkSlot s).bytes ≤ (p-(linkSlot s).base).toNat at delta
  rw [link_eq] at delta
  exact store64_outside _ _ _ _ delta

theorem finish (r : Prefix base a s) (h : Exit base s t) (k : ReturnReady s t)
    (linkValid : (incoming s).Valid)
    (linkRead : ∀ p, (incoming s).Contains p → canonical p = true ∧ a.readable p)
    (code : loaded instructions base t) :
    Both base a t (parentTrace restore t) (execute restore t) ∧ Result s (execute restore t) := by
  have g := r.parser.space
  have fit : 2216+48 ≤ (layoutAt s).bytes := by change _ ≤ 2264;decide
  have grants := restore_data t a h.live (by
    intro i hi
    have eq : t.regs.get .rsp + 328#64 = savedBase s := by
      rw [h.stack];unfold Stack.low layoutAt savedBase;dsimp;bv_omega
    rw [eq]
    by_cases lt : i < 48
    · apply r.parser.stackRead
      apply g.inside _ _ fit
      change (layoutAt s).savedArea.Contains _
      rw [show (layoutAt s).savedArea = entrySaved s from g.saved_eq]
      exact caller_region_contains_offset _ k.area i lt
    · have addr : savedBase s + BitVec.ofNat 64 i = (incoming s).base + BitVec.ofNat 64 (i-48) := by
        rw [show i = 48+(i-48) by omega,BitVec.ofNat_add]
        simp only [incoming,savedBase]
        bv_omega
      rw [addr]
      exact linkRead _ (caller_region_contains_offset _ linkValid _ (by change _ < 8;omega)))
  have z := restore_effect s t k
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,last⟩ := fragments
  exact ⟨Both.main (fragment_replay last h.pc code r.rights grants z.live),
    z.status.trans h.result,by rw [z.memory];exact h.post,z.pc,z.stack,z.saved,z.live⟩

private theorem mem_read {x y : Mem} (eq : byteView x = byteView y) (p : Val) : x.read p = y.read p := by
  have same := congrArg (fun m : Arm64.Memory => m.read8 p) eq
  simpa only [byteView, Arm64.Memory.ofFn, Arm64.Memory.read8] using same

theorem rejected (r : Prefix base a s) (h : Selected base s t) (bad : accepted (key s) = false)
    (away : ∀ p, (output s).Contains p → ¬(layoutAt s).area.Contains p) : Exit base s t := by
  have same (p : Val) : t.mem.read p = (launch base s).mem.read p :=
    mem_read (x := t.mem) (y := (launch base s).mem) (h.memory.failure bad) p
  refine ⟨by rw [h.pc,destination,bad];rfl,h.stack,h.live,h.result,⟨?_,?_⟩,fun p _ => same p⟩
  · intro bytes ok
    rw [rejected_result bad] at ok
    contradiction
  · intro _ p hit
    have other := (launch_effect base s r.live).outside r.parser.space p (away p hit)
    simp only [byteView,Arm64.Memory.ofFn,Arm64.Memory.read8] at other
    exact (same p).trans other

end Crypto.BlsSkToPk.X86_64
