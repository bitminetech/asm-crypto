import Proofs.KzgValidateG1.X86One
import Proofs.KzgValidateG1.Reference
import Proofs.BlsG1Uncompress.X86ZeroReplay
import Proofs.BlsG1Uncompress.InfinityStoreValues

namespace Crypto.KzgValidateG1.X86_64

open X86
open Crypto.KzgValidateG1.Image (x86OneDelta)
open Crypto.BlsG1Uncompress.X86_64 (zeroCode zero_output zero_grants zero_replay_frame zero_replay_live zero_replay_pc zero_observations_public DataGrants)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority replay_observes observations)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView)
open Crypto.BlsFp12Conjugate (copiedRegion copyWords)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.BlsFpNeg.ARM64 (readWords)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 4000000 in
theorem infinity_store_values (base : Val) (s : Cpu) (live : s.ms = none)
    (pc : s.rip = base + 75#64)
    (srcValid : (copiedRegion (base + BitVec.ofInt 64 x86OneDelta) 6).Valid)
    (xValid : (copiedRegion (s.regs.get .rbp) 6).Valid)
    (yValid : (copiedRegion (s.regs.get .rbp + 48#64) 6).Valid)
    (zValid : (copiedRegion (s.regs.get .rbp + 96#64) 6).Valid)
    (xSource : (copiedRegion (s.regs.get .rbp) 6).Disjoint (copiedRegion (base + BitVec.ofInt 64 x86OneDelta) 6))
    (ySource : (copiedRegion (s.regs.get .rbp + 48#64) 6).Disjoint (copiedRegion (base + BitVec.ofInt 64 x86OneDelta) 6))
    (sourceAwayX : ∀ p, (Region.mk (base + BitVec.ofInt 64 x86OneDelta) 48).Contains p → ¬(copiedRegion (s.regs.get .rbp) 6).Contains p)
    (xAwayY : ∀ p, (Region.mk (s.regs.get .rbp) 48).Contains p → ¬(copiedRegion (s.regs.get .rbp + 48#64) 6).Contains p)
    (xAwayZ : ∀ p, (Region.mk (s.regs.get .rbp) 48).Contains p → ¬(copiedRegion (s.regs.get .rbp + 96#64) 6).Contains p)
    (yAwayZ : ∀ p, (Region.mk (s.regs.get .rbp + 48#64) 48).Contains p → ¬(copiedRegion (s.regs.get .rbp + 96#64) 6).Contains p) :
    let s1 := execute OneSite.infinityX.code s
    let s2 := execute OneSite.infinityY.code s1
    let out := execute zeroCode s2
    (readWords (byteView out.mem) (s.regs.get .rbp)).bytes =
        (readWords (byteView s.mem) (base + BitVec.ofInt 64 x86OneDelta)).bytes ∧
      (readWords (byteView out.mem) (s.regs.get .rbp + 48#64)).bytes =
        (readWords (byteView s.mem) (base + BitVec.ofInt 64 x86OneDelta)).bytes ∧
      (readWords (byteView out.mem) (s.regs.get .rbp + 96#64)).bytes = EthLib.Base.ByteOrder.toLE 48 0 := by
  let x := OneSite.infinityX
  let y := OneSite.infinityY
  let s1 := execute x.code s
  let s2 := execute y.code s1
  let out := execute zeroCode s2
  have first := one_replay_frame x base s live pc
  have pc1 : s1.rip = base + BitVec.ofNat 64 y.offset := by
    rw [first.2.2.2, pc]; simp [x, y, OneSite.target, OneSite.offset, Crypto.Poly1305.X86_64.leaWord, BitVec.add_assoc]
  have second := one_replay_frame y base s1 first.2.2.1 pc1
  have output1 : s1.regs.get .rbp = s.regs.get .rbp := first.2.1
  have output2 : s2.regs.get .rbp = s.regs.get .rbp := second.2.1.trans output1
  have mem1 : byteView s1.mem = copyWords (byteView s.mem) (s.regs.get .rbp) (base + BitVec.ofInt 64 x86OneDelta) 6 := by
    simpa [x, OneSite.destination] using store_one x base s live pc srcValid xValid xSource
  have mem2 : byteView s2.mem = copyWords (byteView s1.mem) (s.regs.get .rbp + 48#64) (base + BitVec.ofInt 64 x86OneDelta) 6 := by
    have fits : (copiedRegion (y.destination s1) 6).Valid := by simpa [y, OneSite.destination, output1] using yValid
    have apart : (copiedRegion (y.destination s1) 6).Disjoint (copiedRegion (base + BitVec.ofInt 64 x86OneDelta) 6) := by
      simpa [y, OneSite.destination, output1] using ySource
    simpa [y, OneSite.destination, output1] using store_one y base s1 first.2.2.1 pc1 srcValid fits apart
  have mem3 : byteView out.mem = writeWords (byteView s2.mem) (s.regs.get .rbp + 96#64) (fun _ => 0#64) 6 := by
    rw [zero_output s2 second.2.2.1, output2]
  change (readWords (byteView out.mem) (s.regs.get .rbp)).bytes =
      (readWords (byteView s.mem) (base + BitVec.ofInt 64 x86OneDelta)).bytes ∧
    (readWords (byteView out.mem) (s.regs.get .rbp + 48#64)).bytes =
      (readWords (byteView s.mem) (base + BitVec.ofInt 64 x86OneDelta)).bytes ∧
    (readWords (byteView out.mem) (s.regs.get .rbp + 96#64)).bytes = EthLib.Base.ByteOrder.toLE 48 0
  rw [mem3, mem2, mem1]
  exact Crypto.BlsG1Uncompress.infinity_stored_values (byteView s.mem) (base + BitVec.ofInt 64 x86OneDelta)
    (s.regs.get .rbp) (s.regs.get .rbp + 48#64) (s.regs.get .rbp + 96#64)
    srcValid xValid yValid zValid xValid yValid sourceAwayX xAwayY xAwayZ yAwayZ

def setOK : Instr := ⟨.mov .d (.reg .rax) (.imm 0), 5⟩

def infinitySuffix := zeroCode ++ [setOK]

theorem set_ok_effect (s : Cpu) (live : s.ms = none) :
    step setOK s = { s with regs := s.regs.set .rax 0, rip := s.rip + 5#64 } := by
  simp [setOK, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Value.writeView,
    Value.trunc]

private theorem zero_append_grants (rights : Authority) (ops : List Instr) (s : Cpu)
    (g : DataGrants rights ops s) : DataGrants rights (ops ++ [setOK]) s := by
  induction ops generalizing s with
  | nil => exact ⟨⟨[], rfl, by simp⟩, trivial⟩
  | cons i rem ih => exact ⟨g.1, ih (step i s) g.2⟩

theorem zero_link {adx : Bool} {base : Val} {rights : Authority} (s : Cpu)
    (pc : s.rip = base + 189#64) (image : loaded (bytes adx) base s)
    (entry : CodeAuthority (bytes adx) base rights) (live : s.ms = none)
    (grants : DataGrants rights zeroCode s) :
    let z := execute zeroCode s
    let out := execute infinitySuffix s
    LinkedReplay (family adx base) rights s (observations infinitySuffix s) out ∧
      out.regs.get .rax = 0 ∧ out.mem = z.mem ∧ out.rip = base + 242#64 ∧
      out.regs.get .rsp = s.regs.get .rsp ∧ out.ms = none := by
  let z := execute zeroCode s
  have effect : execute infinitySuffix s = step setOK z := by
    rw [infinitySuffix, Crypto.Poly1305.X86_64.execute_append]
    rfl
  have active := zero_replay_live s live
  have fin := set_ok_effect z active
  have endLive : (execute infinitySuffix s).ms = none := by rw [effect, fin]; exact active
  have check : checkFragmentIn (bytes adx) 189 infinitySuffix = true := by cases adx <;> decide +kernel
  obtain ⟨_, run⟩ := wrapper_replay check pc image entry (zero_append_grants _ _ _ grants) endLive
  have next : z.rip = base + 237#64 := by
    rw [zero_replay_pc s live, pc, BitVec.add_assoc]
    rfl
  refine ⟨(replay_observes run) ▸ wrapper_link run, ?_, ?_, ?_, ?_, endLive⟩ <;>
    rw [effect, fin]
  · simp [Regs.get_set_same]
  · rw [next, BitVec.add_assoc]; rfl
  · simp (config := {decide := true}) only [Regs.get_set_ne]
    exact (zero_replay_frame s live).1

theorem zero_suffix_observations (s t : Cpu) (liveS : s.ms = none) (liveT : t.ms = none)
    (pc : s.rip = t.rip) (dst : s.regs.get .rbp = t.regs.get .rbp) :
    observations infinitySuffix s = observations infinitySuffix t := by
  simp only [infinitySuffix, Crypto.BlsG1Neg.X86_64.observations_append,
    zero_observations_public s t liveS liveT pc dst]
  have pos : (execute zeroCode s).rip = (execute zeroCode t).rip := by
    rw [zero_replay_pc s liveS, zero_replay_pc t liveT, pc]
  simp [observations, setOK, Crypto.BlsFpNeg.X86_64.localAccesses,
    Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, pos]

end Crypto.KzgValidateG1.X86_64
