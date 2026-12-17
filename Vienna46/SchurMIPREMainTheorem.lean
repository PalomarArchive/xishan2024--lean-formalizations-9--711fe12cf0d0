module
public import Vienna46.SchurMIPREUndecidability
public import MIPRE.MainTheorem

@[expose] public section
namespace Vienna46

theorem noClock_uniform_work_approximation :
    ¬ ∃ f : RawWorkInput → SchurRawRat, Computable f ∧ RawWorkAccurate f :=
  schurNoWorkEstimate_of_MIPRE HaltingGameValue.halting_reduces_to_gameValue

theorem noClock_uniform_zero_attainment :
    ¬ ∃ f : RawZeroInput → Bool, Computable f ∧ RawZeroAccurate false f :=
  schurNoWorkZeroTest_of_MIPRE HaltingGameValue.halting_reduces_to_gameValue false

theorem noClock_uniform_zero_infimum :
    ¬ ∃ f : RawZeroInput → Bool, Computable f ∧ RawZeroAccurate true f :=
  schurNoWorkZeroTest_of_MIPRE HaltingGameValue.halting_reduces_to_gameValue true

theorem noClock_uniform_partial_work_approximation :
    ¬ ∃ f : RawWorkInput → Part SchurRawRat, Partrec f ∧
      (∀ a, workInputValid a = true → (f a).Dom) ∧ RawWorkPartialAccurate f :=
  schurNoPartialWorkEstimate_of_MIPRE HaltingGameValue.halting_reduces_to_gameValue

theorem noClock_uniform_partial_zero_attainment :
    ¬ ∃ f : RawZeroInput → Part Bool, Partrec f ∧
      (∀ a, a.2.valid a.1 = true → (f a).Dom) ∧ RawZeroPartialAccurate false f :=
  schurNoPartialWorkZeroTest_of_MIPRE HaltingGameValue.halting_reduces_to_gameValue false

theorem noClock_uniform_partial_zero_infimum :
    ¬ ∃ f : RawZeroInput → Part Bool, Partrec f ∧
      (∀ a, a.2.valid a.1 = true → (f a).Dom) ∧ RawZeroPartialAccurate true f :=
  schurNoPartialWorkZeroTest_of_MIPRE HaltingGameValue.halting_reduces_to_gameValue true

end Vienna46
