import Proofs.RISCV64.SailScheduledCall

namespace Crypto.RISCV64

open Crypto.Baseline (CallAccess DataRace)
open Crypto.ARM64.Imported (memoryBytes32)
open SailPort

/-- The ABI entry, physical placement and architectural state at the call. -/
structure SailEntry (base : Addr) (s : CPU) (m : Machine) (message : Crypto.Reference.ByteList)
    (extent : Nat) : Prop where
  caller : CallerEntry base s message extent
  placement : CallerPlacement base s extent
  board : ScalarBoard m
  state : StateAgrees m s

def FunctionalSafety : Prop :=
  ∀ base s m message extent, SailEntry base s m message extent →
    ∃ final out, (runToReturn (callSteps message.bytes.size)).run m = .ok true final ∧
      StateAgrees final out ∧ CallResult s out message ∧ FrameResult s out

def ConcurrentSafety : Prop :=
  ∀ base s m message extent, SailEntry base s m message extent →
    ∀ (env : BorrowedEnvironment base s extent) (timing : TimingProfile),
    ∃ final out events cost, runScheduled env.schedule timing 0 m s (callSteps message.bytes.size) =
      some (final,out,events,cost) ∧ StateAgrees final out ∧ CallResult s out message ∧
      ∀ a ∈ events, ∀ tick st, ¬DataRace (memoryEvent a) (env.events tick st)

def Observed {base : Addr} {extent : Nat} (s : CPU) (m : Machine)
    (message : Crypto.Reference.ByteList) (env : BorrowedEnvironment base s extent)
    (timing : TimingProfile) (events : List Access) (cost : Nat) : Prop :=
  ∃ final out, runScheduled env.schedule timing 0 m s (callSteps message.bytes.size) =
    some (final,out,events,cost) ∧ StateAgrees final out

def PublicControl : Prop :=
  ∀ base s t l r a b n k, SailEntry base s l a n → SailEntry base t r b k → SamePublicCall s t a b →
    ∀ (envS : BorrowedEnvironment base s n) (envT : BorrowedEnvironment base t k) (timing : TimingProfile),
      ∃ events costS costT, Observed s l a envS timing events costS ∧ Observed t r b envT timing events costT

def Disclosures : Prop :=
  ∀ base s m message extent, SailEntry base s m message extent → ∀ final,
    (runToReturn (callSteps message.bytes.size)).run m = .ok true final →
    ∃ out, StateAgrees final out ∧
      memoryBytes32 out.mem (s.reg 11) = (Crypto.Reference.sha256 message).2.map UInt8.toBitVec ∧ FrameResult s out

def ModeledTiming : Prop :=
  ∀ base s t l r a b n k, SailEntry base s l a n → SailEntry base t r b k → SamePublicCall s t a b →
    ∀ (envS : BorrowedEnvironment base s n) (envT : BorrowedEnvironment base t k) (timing : TimingProfile),
      ∃ cost left right, Observed s l a envS timing left cost ∧ Observed t r b envT timing right cost

def LeafEffects : Prop :=
  ∀ base s m message extent, SailEntry base s m message extent →
    ∀ (env : BorrowedEnvironment base s extent) (timing : TimingProfile) events cost,
      Observed s m message env timing events cost →
      ∀ a ∈ events, CallAccess (callBorrow base s extent) (memoryEvent a)

private theorem observed_call {base : Addr} {s : CPU} {m : Machine} {a : Crypto.Reference.ByteList} {n : Nat}
    (e : SailEntry base s m a n) (env : BorrowedEnvironment base s n) (p : TimingProfile) :
    Observed s m a env p (accessTrace (callCode a.bytes.size) s) (p.runCost (callCode a.bytes.size) s) := by
  obtain ⟨final,out,ran,view,_⟩ := sha256_sail_scheduled e.caller e.placement env p e.board e.state
  exact ⟨final,out,ran,view⟩

def modeledRequirements : Crypto.Baseline.Stateless.Requirements where
  referenceAndSafety := FunctionalSafety
  concurrentExecution := ConcurrentSafety
  publicControlAndAddresses := PublicControl
  permittedDisclosures := Disclosures
  instructionTiming := ModeledTiming
  leafAndEffects := LeafEffects

theorem modeled_baseline : Crypto.Baseline.Stateless.Equal modeledRequirements := by
  constructor
  · intro base s m a n e
    exact sha256_sail_call e.caller e.placement e.board e.state
  · intro base s m a n e env p
    obtain ⟨final,out,ran,view,result,safe⟩ := sha256_sail_scheduled e.caller e.placement env p e.board e.state
    exact ⟨final,out,_,_,ran,view,result,fun access h => (safe access h).2⟩
  · intro base s t l r a b n k left right publicData envS envT p
    have eq := caller_public_trace base s t a b n k left.caller right.caller publicData
    exact ⟨_,_,_,observed_call left envS p,eq.symm ▸ observed_call right envT p⟩
  · intro base s m a n e final ran
    obtain ⟨actual,out,checked,view,result,frame⟩ := sha256_sail_call e.caller e.placement e.board e.state
    rw [ran] at checked
    cases checked
    exact ⟨out,view,result.digest,frame⟩
  · intro base s t l r a b n k left right publicData envS envT p
    have eq := call_public_cost p base s t a.bytes b.bytes left.caller.decoded_layout.1
      right.caller.decoded_layout.1 publicData.regs publicData.count publicData.payload
    exact ⟨_,_,_,observed_call left envS p,eq.symm ▸ observed_call right envT p⟩
  · intro base s m a n e env p events cost observed
    obtain ⟨actual,actualOut,ran,_⟩ := observed
    obtain ⟨final,out,checked,_,_,effects⟩ := sha256_sail_scheduled e.caller e.placement env p e.board e.state
    rw [ran] at checked
    cases checked
    exact fun access h => (effects access h).1

end Crypto.RISCV64
