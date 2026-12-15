import Proofs.BlsEthAggregatePubkeys.X86ToCompress

namespace Crypto.BlsEthAggregatePubkeys.X86_64
open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView savedReg)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Mul.Standard.X86_64 (entrySaved parentTrace)
open Crypto.HMACSHA256.X86_64 (pushedMemory savedBase store64_outside)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta read8_of_cell)
open Crypto.BlsFpMul.X86_64 (readLimbs)
set_option maxRecDepth 20000
set_option maxHeartbeats 2500000

variable {adx : Bool} {base : Val} {s t u : Cpu} {a : Authority}

theorem ready (r : Resources adx base a s) (h : Exit base s t)
    (target : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true)
    (link : t.mem.readSize .q (s.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp)) : ReturnReady s t := by
  have g := r.good
  have eq : (layoutAt s).savedArea = entrySaved s := g.saved_eq
  have fit : 3160+48 ≤ (layoutAt s).bytes := by change _ ≤ 3208;decide
  refine ⟨h.stack,h.live,target,link,by rw [← eq];exact g.extent _ _ fit,?_⟩
  intro p hit
  rw [← eq] at hit
  rw [h.saved p hit,(launch_effect base s r.live).memory]
  have delta := caller_outside_delta _ (g.extent 3000 8 (by change _ ≤ 3208;decide)) p
    (fun z => g.separate 3000 8 _ _ (by decide) fit p ⟨z,hit⟩)
  change (linkSlot s).bytes ≤ (p-(linkSlot s).base).toNat at delta
  rw [link_eq] at delta
  exact store64_outside _ _ _ _ delta

theorem finish (r : Resources adx base a s) (h : Exit base s t) (k : ReturnReady s t)
    (linkValid : (incoming s).Valid)
    (linkRead : ∀ p, (incoming s).Contains p → canonical p = true ∧ a.readable p)
    (code : loaded instructions base t) :
    Crypto.X86_64.Linked.LinkedReplay (mainFamily base) a t (parentTrace restore t) (execute restore t) ∧ Result s (execute restore t) := by
  have g := r.good
  have fit : 3160+48 ≤ (layoutAt s).bytes := by change _ ≤ 3208;decide
  have grants := restore_data t a h.live (by
    intro i hi
    have eq : t.regs.get .rsp + 152#64 = savedBase s := by
      rw [h.stack];unfold Stack.low layoutAt savedBase;dsimp;bv_omega
    rw [eq]
    by_cases lt : i < 48
    · apply r.stackRead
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
  obtain ⟨_,_,_,_,_,_,last⟩ := fragments
  exact ⟨(fragment_replay last h.pc code r.rights grants z.live),
    z.status.trans h.result,by rw [z.memory];exact h.post,z.pc,z.stack,z.saved,z.live⟩


open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG1Mul.Standard.X86_64 (parent_trace_length)

def compressBound : Bool → Nat
  | true => BlsG1Compress.X86_64.ADX.instructionBound
  | false => BlsG1Compress.X86_64.instructionBound

def instructionBound (adx : Bool) (s : Cpu) := childBound adx s + compressBound adx + 24

theorem restore_length (t : Cpu) : (parentTrace restore t).length = 8 := by
  rw [parent_trace_length]
  decide +kernel
theorem success_length (t : Cpu) : (parentTrace success t).length = 1 := by
  rw [parent_trace_length]
  decide +kernel
theorem compress_length (t : Cpu) : (compressTrace t).length = 3 := by
  rw [compressTrace,List.length_append,parent_trace_length]
  change compressArgs.length + 1 = 3
  decide +kernel

variable {x y : Cpu} {b : Authority}

abbrev Valid (adx : Bool) (base : Val) (a : Authority) (s : Cpu) := Resources adx base (authority adx base s a) s
abbrev Replay (adx : Bool) (base : Val) (a : Authority) (s : Cpu) := Path adx base (authority adx base s a) s s

theorem close {e} (r : Valid adx base a s) (run : Replay adx base a s e t) (h : Exit base s t) :
    Replay adx base a s (e ++ parentTrace restore t) (execute restore t) ∧ Result s (execute restore t) := by
  have k := r
  have code := run.keeps_code ⟨k.rights.code,k.rights.separate⟩ k.code
  have link : t.mem.readSize .q (s.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp) := by
    apply Crypto.BlsG1Double.Standard.X86_64.read64_agree
    intro j
    have mem := caller_region_contains_offset _ r.linkValid j.val j.isLt
    have shared : (scopeAt adx base s).shared _ := .inr (.inr (.inr (.inl mem)))
    apply run.keeps_unwritable
    intro w
    exact w.2.elim (fun p => r.stackAway _ p shared) (fun p => r.outputAway _ p (.inl shared))
  obtain ⟨q,z⟩ := finish k h (ready k h r.returnPC link) r.linkValid r.linkRead code
  exact ⟨run.append (embed_main q),z⟩

theorem close_pair {e} (r : Valid adx base a s) (w : Valid adx base b t)
    (same : SamePublic s t) (p : Replay adx base a s e x) (q : Replay adx base b t e y)
    (h : Exit base s x) (k : Exit base t y) (bound : e.length+8 ≤ instructionBound adx s) :
    ∃ u v, ∃ f : List Event, Replay adx base a s f u ∧ Replay adx base b t f v ∧
      f.length ≤ instructionBound adx s ∧ Result s u ∧ Result t v := by
  obtain ⟨a₁,a₂⟩ := close r p h
  obtain ⟨b₁,b₂⟩ := close w q k
  have sp : layoutAt s = layoutAt t := by rw [layoutAt,layoutAt,same.stack]
  rw [← restore_public x y h.live k.live (h.pc.trans k.pc.symm) (by rw [h.stack,k.stack,sp])] at b₁
  exact ⟨_,_,_,a₁,b₁,by rw [List.length_append,restore_length];exact bound,a₂,b₂⟩

theorem success_path {e} (r : Valid adx base a s) (run : Replay adx base a s e t)
    (pos : t.rip = base+47#64) (live : t.ms = none) :
    Replay adx base a s (e ++ parentTrace success t) (execute success t) := by
  have k := r
  have code := run.keeps_code ⟨k.rights.code,k.rights.separate⟩ k.code
  obtain ⟨_,_,_,_,_,ok,_⟩ := fragments
  have q := fragment_replay ok pos code k.rights (success_grants _ _) (success_effect t live).2.2.2.2
  exact run.append (embed_main q)

end Crypto.BlsEthAggregatePubkeys.X86_64
