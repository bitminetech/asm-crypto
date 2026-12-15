import Proofs.BlsSkToPk.X86Input
import Proofs.BlsSkToPk.Parsed

namespace Crypto.BlsSkToPk.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsSecretKey.X86_64 (Invocation replay observe_path observations)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace entrySaved)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.ChaCha20.X86_64 (execute)

set_option maxRecDepth 20000
set_option maxHeartbeats 3500000

structure Both (base : Val) (a : Authority) (s : Cpu) (e : List Event) (t : Cpu) : Prop where
  standard : ∀ affine, LinkedReplay (family base affine) a s e t
  accelerated : ∀ affine, LinkedReplay (ADX.family base affine) a s e t

variable {base : Val} {a : Authority} {s t u : Cpu} {e f : List Event}

theorem Both.append (p : Both base a s e t) (q : Both base a t f u) : Both base a s (e ++ f) u :=
  ⟨fun i => (p.standard i).append (q.standard i),fun i => (p.accelerated i).append (q.accelerated i)⟩

theorem Both.main (p : LinkedReplay (mainFamily base) a s e t) : Both base a s e t :=
  ⟨fun _ => embed_main p,fun _ => ADX.embed_main p⟩

def launchTrace (s : Cpu) := parentTrace capture s ++ Child.secret.events (execute capture s)

theorem launch_public (live : s.ms = none) (live' : t.ms = none) (pc : s.rip = t.rip)
    (sp : s.regs.get .rsp = t.regs.get .rsp) : launchTrace s = launchTrace t := by
  have h := capture_effect s live
  have k := capture_effect t live'
  rw [launchTrace,launchTrace,capture_public s t live live' pc sp,Child.events,Child.events,
    h.stack,k.stack,h.pc,k.pc,pc,sp]

theorem launch_path (pc : s.rip = base) (live : s.ms = none)
    (good : (layoutAt s).Good)
    (code : loaded instructions base s) (rights : CodeAuthority instructions base a)
    (target : canonical (secretBase base) = true)
    (write : ∀ p, (layoutAt s).area.Contains p → canonical p = true ∧ a.writable p) :
    Both base a s (launchTrace s) (launch base s) := by
  have h := capture_effect s live
  have saved : (layoutAt s).savedArea = entrySaved s := good.saved_eq
  have fit : 2216+48 ≤ (layoutAt s).bytes := by change 2216+48 ≤ 2264; decide
  have data := capture_grants s a live (by rw [← saved]; exact good.extent _ _ fit)
    (by rw [← saved]; exact fun p hit => write p (good.inside _ _ fit p hit))
  have first := fragment_replay fragments.1 (by simpa using pc) code rights data h.live
  have call := Child.secret.replay (s := execute capture s) (base := base) (a := a)
    (by rw [h.pc,pc]; rfl) h.live target (first.keeps_code ⟨rights.code,rights.separate⟩ code) rights
  apply Both.main
  apply first.append
  apply call
  intro p hit
  obtain ⟨j,small,rfl⟩ := hit
  apply write
  have fits : 1880+8 ≤ (layoutAt s).bytes := by change 1880+8 ≤ 2264; decide
  have eq : ((layoutAt s).part 1880 8).base = (execute capture s).regs.get .rsp - 8#64 := by
    rw [h.stack]
    unfold Stack.part Stack.area Stack.bytes Crypto.HMACSHA256.stackRegion
      Crypto.HMACSHA256.regionSlice layoutAt
    bv_omega
  rw [← eq]
  exact good.inside _ _ fits _ (Crypto.ARM64.Imported.caller_region_contains_offset _
    (good.extent _ _ fits) j small)

theorem secret_replay (c : Invocation (secretBase base))
    (read : ∀ p, c.authority.readable p → a.readable p)
    (write : ∀ p, c.authority.writable p → a.writable p)
    (exec : ∀ p, c.authority.executable p → a.executable p) :
    Both base a c.cpu (observations (secretBase base) (c.cpu.regs.get .rdi)
      (c.cpu.regs.get .rsi) (c.cpu.regs.get .rsp) (accepted (key c.cpu))) (secretOut c.cpu) := by
  obtain ⟨events,path⟩ := replay c
  have obs := Option.some.inj ((Crypto.BlsSecretKey.X86_64.Replay.observed path).symm.trans (observe_path c))
  rw [obs] at path
  exact ⟨fun _ => widen (embed_secret path) read write exec,
    fun _ => widen (ADX.embed_secret path) read write exec⟩

end Crypto.BlsSkToPk.X86_64
