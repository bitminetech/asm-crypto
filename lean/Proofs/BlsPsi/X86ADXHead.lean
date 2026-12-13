import Proofs.BlsPsi.X86ADXLocal
import Proofs.BlsPsi.X86ADXInvocation
import Proofs.BlsPsi.X86ADXCapture
import Proofs.BlsPsi.X86ADXScanMany

namespace Crypto.BlsPsi.X86_64.ADX

open X86 Crypto.Baseline
open Crypto.BlsPsi2.X86_64 (scans)
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Crypto.X86_64 (DataByte Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants data_grants_append callerEnter)
open Crypto.HMACSHA256.X86_64 (saveRegister)

private theorem save_grants (a : Authority) (s : Cpu) (slots : List (GPR × Nat)) (live : s.ms = none)
    (safe : ∀ i < 8 * slots.length, ∀ j < 8, i % 8 = 0 →
      let p := s.regs.get .rsp - BitVec.ofNat 64 (i + 8) + BitVec.ofNat 64 j
      canonical p = true ∧ a.writable p) :
    DataGrants a (slots.map (fun (r,n) => ⟨.push .q (.reg r),n⟩)) s := by
  induction slots generalizing s with
  | nil => trivial
  | cons slot more ih =>
    let inst : Instr := ⟨.push .q (.reg slot.1),slot.2⟩
    have effect : step inst s = saveRegister s slot := by
      change step ⟨.push .q (.reg slot.1),slot.2⟩ s = _
      rw [step_push_reg _ _ live]
      simp [saveRegister,Cpu.getReg,Value.trunc_q,Size.bytes]
    change DataGrants a (inst :: _) s
    refine ⟨⟨[⟨true,s.regs.get .rsp-8#64,8⟩],rfl,?_⟩,?_⟩
    · intro access member p byte
      obtain rfl := List.mem_singleton.mp member
      obtain ⟨j,within,rfl⟩ := byte
      exact safe 0 (by simp) j within rfl
    · rw [effect]
      apply ih (saveRegister s slot) (by exact live)
      intro i hi j hj aligned
      have next := safe (i+8) (by simp; omega) j hj (by omega)
      simpa only [saveRegister,Regs.get_set_same,BitVec.sub_sub,← BitVec.ofNat_add,Nat.add_comm 8] using next

private theorem enter_grants {base : Val} (c : Invocation base) : DataGrants c.authority capture c.cpu := by
  rw [capture, data_grants_append, callerEnter, data_grants_append]
  refine ⟨⟨save_grants _ _ _ c.live ?_,⟨⟨[],rfl,by simp⟩,trivial⟩⟩,?_⟩
  · intro i fits j byte _
    have bound : i < 48 := fits
    have addr : c.cpu.regs.get .rsp-BitVec.ofNat 64 (i+8)+BitVec.ofNat 64 j =
        (frame c.cpu).base+BitVec.ofNat 64 (1856-i+j) := by
      change _ = c.cpu.regs.get .rsp-1864#64+BitVec.ofNat 64 (1856-i+j)
      rw [BitVec.ofNat_add,BitVec.ofNat_add,← BitVec.ofNat_sub_ofNat_of_le (w := 64) 1856 i (by omega) (by omega)]
      bv_omega
    change canonical (c.cpu.regs.get .rsp-BitVec.ofNat 64 (i+8)+BitVec.ofNat 64 j) = true ∧ _
    rw [addr]
    exact c.writeStack _ (caller_region_contains_offset _ (frame_valid c) _ (by change _ < 1864; omega))
  · exact ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩

theorem capture_replay {base : Val} (c : Invocation base) :
    LinkedReplay (wrapper base) c.authority c.cpu (localTrace capture c.cpu) (execute capture c.cpu) :=
  walk_local entry_checked (by decide +kernel) (by simpa using c.pc) (c.loaded .wrapper) (c.rights .wrapper)
    (enter_grants c) (capture_effect c.cpu c.live).live

def headTrace (s : Cpu) : List Event :=
  localTrace capture s ++ scanSchedule (s.rip+35#64) (s.regs.get .rdi+192#64) 12

theorem through_scan {base : Val} (c : Invocation base) :
    LinkedReplay (wrapper base) c.authority c.cpu (headTrace c.cpu) (scans (execute capture c.cpu) 12) := by
  have head := capture_replay c
  have p := capture_effect c.cpu c.live
  have fitting (i : Fin 12) (b : Val)
      (byte : DataByte ⟨false,(execute capture c.cpu).regs.get .rcx+BitVec.ofNat 64 (8*i.val),8⟩ b) :
      canonical b = true ∧ c.authority.readable b := by
    obtain ⟨j,width,rfl⟩ := byte
    have pos := i.isLt
    change j < 8 at width
    rw [p.scan,BitVec.add_assoc,BitVec.add_assoc,← show BitVec.ofNat 64 192 = 192#64 from rfl,
      ← BitVec.ofNat_add,← BitVec.ofNat_add]
    exact c.readPoint _ (caller_region_contains_offset _ c.pointValid _ (by change _ < 288; omega))
  have scans := scan_many_replay (p.pc.trans (congrArg (· + 35#64) c.pc))
    (head.keeps_code (c.rights .wrapper) (c.loaded .wrapper)) (c.rights .wrapper) p.live fitting 12 (by decide)
  rw [p.pc,p.scan] at scans
  exact head.append scans

end Crypto.BlsPsi.X86_64.ADX
