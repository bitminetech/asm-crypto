import Proofs.BlsG1Uncompress.X86CallerFiniteFinish

set_option maxRecDepth 24000
namespace Crypto.BlsG1Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Environment Event ReportedAccess byteView platformState)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)

def callerPoint (s t : Cpu) : Crypto.BlsG1Neg.Point :=
  ⟨(readWords (byteView t.mem) (s.regs.get .rsi)).bytes,
    (readWords (byteView t.mem) (s.regs.get .rsi + 48#64)).bytes,
    (readWords (byteView t.mem) (s.regs.get .rsi + 96#64)).bytes⟩

structure ScheduledSuccess (fast : Bool) (base : Val) (rights : Authority) (s : Cpu)
    (env : Environment (callerScope fast base s)) (events : List Event) (t : Cpu) : Prop where
  run : LinkedSchedule (completeFamily fast base) rights env 0 s events t
  abi : CallerABI s t
  status : t.regs.get .rax = 0#64
  reference : Crypto.BlsG1Uncompress.reference (callerEncoded s) = some (callerPoint s t)
  readonly : ∀ p, (callerScope fast base s).shared p → t.mem.read p = s.mem.read p
  platform : platformState t = platformState s
  access : ∀ e ∈ events, CallAccess (callerScope fast base s) (ReportedAccess e.1 e.2.1 e.2.2)

theorem caller_point_preserved {fast : Bool} {base : Val} {rights : Authority} {s t u : Cpu}
    (res : CallerResources fast base rights s)
    (same : ∀ p, (callerOutput s).Contains p → t.mem.read p = u.mem.read p) :
    callerPoint s t = callerPoint s u := by
  have words (off : Nat) (fits : off + 48 ≤ 144) :
      readWords (byteView t.mem) (s.regs.get .rsi + BitVec.ofNat 64 off) =
        readWords (byteView u.mem) (s.regs.get .rsi + BitVec.ofNat 64 off) := by
    apply Crypto.BlsFp12Conjugate.words_agree _ _
    · exact regionSlice_valid (callerOutput s) off 48 res.outputValid fits
    · intro p held
      simp only [byteView, Arm64.Memory.ofFn]
      rw [same p (regionSlice_inside (callerOutput s) off 48 res.outputValid fits p held)]
  have x := words 0 (by decide)
  have y := words 48 (by decide)
  have z := words 96 (by decide)
  unfold callerPoint
  rw [show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero] at x
  rw [x, y, z]

theorem schedule_success {fast : Bool} {base : Val} {rights : Authority} {s t : Cpu} {events}
    (res : CallerResources fast base rights s)
    (path : LinkedReplay (completeFamily fast base) (callerAuthority fast base s rights) s events t)
    (env : Environment (callerScope fast base s)) (abi : CallerABI s t)
    (status : t.regs.get .rax = 0#64)
    (ref : Crypto.BlsG1Uncompress.reference (callerEncoded s) = some (callerPoint s t)) :
    ∃ out, ScheduledSuccess fast base rights s env events out := by
  obtain ⟨mem, run, same, owned⟩ := caller_schedule res path env
  refine ⟨_, run, ⟨abi.stack, abi.returnPC, abi.saved, abi.live⟩, status, ?_, ?_, path.keeps_platform, owned⟩
  · rw [show callerPoint s {t with mem := mem} = callerPoint s t from
      caller_point_preserved res (fun p held => same p (Or.inr (Or.inr held)))]
    exact ref
  · intro p held
    exact (same p (Or.inl held)).trans (path.keeps_unwritable p (fun write => res.separate p write.2 held))

end Crypto.BlsG1Uncompress.X86_64

