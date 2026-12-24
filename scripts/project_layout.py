"""Resolve the explicitly listed Lean modules through their Lake source directories."""
from pathlib import Path
import tomllib


def project_sources(root: Path):
    root = root.resolve()
    config = tomllib.loads((root / 'lakefile.toml').read_text())
    sources, directories = {}, {}
    for library in config['lean_lib']:
        directory = (root / library.get('srcDir', '.')).resolve()
        if not directory.is_relative_to(root):
            raise ValueError(f'Source directory outside repository: {directory}')
        for module in library.get('roots', [library['name']]):
            path = directory / (module.replace('.', '/') + '.lean')
            if module in sources or not path.is_file():
                raise ValueError(f'Duplicate or missing module: {module}')
            sources[module] = path
            directories[module] = directory
    actual = {p for p in root.rglob('*.lean')
              if not {'.lake', '.git'}.intersection(p.relative_to(root).parts)}
    if actual != set(sources.values()):
        raise ValueError(f'Unconfigured Lean sources: {actual.symmetric_difference(sources.values())}')
    return sources, directories
