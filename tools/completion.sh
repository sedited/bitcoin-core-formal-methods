_fm_names() {
  case $1 in
    configs) just _configs "$2" 2> /dev/null ;;
    linkcfgs) just _configs --link "$2" 2> /dev/null ;;
    *) just models 2> /dev/null | awk -v k="$1" 'k == "any" || $2 == k {print $1}' | sort -u ;;
  esac
}

_fm_kind() {
  local recipe= name= pos=0 w
  for w in "$@"; do
    [[ $w == -* || $w == *=* ]] && continue
    if [[ -z $recipe ]]; then recipe=$w; else pos=$((pos + 1)); [[ $pos == 1 ]] && name=$w; fi
  done
  case $recipe in
    check) [[ $pos == 0 ]] && echo any || echo "configs $name" ;;
    expect) [[ $pos == 0 ]] && echo tla || echo "configs $name" ;;
    differential-check) [[ $pos == 0 ]] && echo any || echo "linkcfgs $name" ;;
    differential-fuzz|mutate) [[ $pos == 0 ]] && echo any ;;
    coverage) echo any ;;
  esac
}

if [[ -n ${ZSH_VERSION-} ]]; then
  eval "$(JUST_COMPLETE=zsh just)"
  _fm_just() {
    local kind=(${=$(_fm_kind "${(@)words[2,CURRENT-1]}")})
    local -a items
    if [[ -z $kind || $PREFIX == */* ]] || { items=(${(f)"$(_fm_names $kind | sed -E 's/^([^ ]+) +/\1:/')"}); ! _describe -t names name items; }; then
      _clap_dynamic_completer_just
    fi
  }
  compdef _fm_just just
else
  eval "$(JUST_COMPLETE=bash just)"
  _fm_just() {
    local kind cur=${COMP_WORDS[COMP_CWORD]}
    COMPREPLY=()
    kind=$(_fm_kind "${COMP_WORDS[@]:1:COMP_CWORD-1}")
    [[ -n $kind && $cur != */* ]] && COMPREPLY=($(compgen -W "$(_fm_names $kind | awk '{print $1}')" -- "$cur"))
    [[ ${#COMPREPLY[@]} -gt 0 ]] || _clap_complete_just
  }
  complete -o bashdefault -o nosort -F _fm_just just
fi
